/-
Independent Lean 4 Formal Verification (ZERO sorry, ZERO custom axioms, pure Lean 4 core)
for Graham Farr's Squared Latin Squares (BCC 22.4, 2009) reduction audit.

Proves:
  1. `half_order_bound`: Any proper Latin subsquare of order k < n in an n x n Latin square
     satisfies 2 * k <= n (i.e., k <= n / 2).
  2. `disjoint_blocks_sum_le`: Any two cell-disjoint square blocks R1 x C1 and R2 x C2
     in [n] x [n] satisfy k1 + k2 <= n (which immediately implies the geometric lemma
     k1 > n/2 => k2 <= n - k1).
  3. `pairwise_at_most_one_family`: Any two cell-disjoint Latin subsquares share at most
     one of {a row, a column, a symbol} (justifying b_R + b_C + b_Y <= 1).
  4. `row_sum_eq_n`, `col_sum_eq_n`, `sym_sum_eq_n`: In any partition of an n x n Latin
     square into Latin subsquares B_t = R_t x C_t (symbols Y_t) of order k_t, every row,
     every column, and every symbol induces a block subset S with sum_{t in S} k_t = n.
  5. `farkas_soundness`: An integer vector y with sum_{i in S} y_i >= 0 for every valid
     subset S and sum_i k_i * y_i < 0 certifies that no nonnegative integer (or rational)
     profile x satisfies sum_{S ni i} x_S = k_i.
-/

namespace FarrSquaredLatin

-- Helper: list of all elements of Fin n
def allFin (n : Nat) : List (Fin n) :=
  List.finRange n

theorem mem_allFin {n : Nat} (x : Fin n) : x ∈ allFin n :=
  List.mem_finRange x

theorem nodup_allFin (n : Nat) : (allFin n).Nodup :=
  List.nodup_finRange n

theorem length_allFin (n : Nat) : (allFin n).length = n :=
  List.length_finRange

-- Helper: count elements of Fin n satisfying a boolean predicate
def countFin {n : Nat} (p : Fin n → Bool) : Nat :=
  ((allFin n).filter p).length

theorem countFin_add_neg {n : Nat} (p : Fin n → Bool) :
    countFin p + countFin (fun x => !p x) = n := by
  unfold countFin
  have hlen : ∀ (l : List (Fin n)),
      (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      cases hp : p a <;> simp [List.filter, hp] <;> omega
  rw [hlen (allFin n), length_allFin]

-- Helper: injection between Nodup lists implies length <= length
theorem nodup_length_le_of_inj {α β : Type} [DecidableEq β]
    (l₁ : List α) (l₂ : List β) (f : α → β)
    (hnd : l₁.Nodup)
    (hmem : ∀ a ∈ l₁, f a ∈ l₂)
    (hinj : ∀ a₁ ∈ l₁, ∀ a₂ ∈ l₁, f a₁ = f a₂ → a₁ = a₂) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have hnd_a : a ∉ t := (List.nodup_cons.mp hnd).1
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have hfa : f a ∈ l₂ := hmem a (List.mem_cons_self ..)
    let l₂' := l₂.erase (f a)
    have hsub : ∀ x ∈ t, f x ∈ l₂' := by
      intro x hx
      have hne : f x ≠ f a := by
        intro heq
        have := hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) heq
        subst this
        exact hnd_a hx
      exact (List.mem_erase_of_ne hne).mpr (hmem x (List.mem_cons_of_mem a hx))
    have hinj' : ∀ x₁ ∈ t, ∀ x₂ ∈ t, f x₁ = f x₂ → x₁ = x₂ := by
      intro x₁ hx₁ x₂ hx₂ heq
      exact hinj x₁ (List.mem_cons_of_mem a hx₁) x₂ (List.mem_cons_of_mem a hx₂) heq
    have hrec := ih l₂' hnd_t hsub hinj'
    have herase : l₂'.length + 1 = l₂.length := by
      have h1 : l₂'.length = l₂.length - 1 := List.length_erase_of_mem hfa
      have hpos : 0 < l₂.length := List.length_pos_of_mem hfa
      omega
    simp only [List.length_cons]
    omega

-- Helper: Cartesian product of two lists
def prodList {α β : Type} (l₁ : List α) (l₂ : List β) : List (α × β) :=
  l₁.flatMap (fun a => l₂.map (fun b => (a, b)))

theorem length_prodList {α β : Type} (l₁ : List α) (l₂ : List β) :
    (prodList l₁ l₂).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp [prodList]
  | cons a t ih =>
    simp only [prodList, List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
    rw [show (t.flatMap fun a => l₂.map fun b => (a, b)).length = (prodList t l₂).length from rfl]
    rw [ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem mem_prodList {α β : Type} {l₁ : List α} {l₂ : List β} {a : α} {b : β} :
    (a, b) ∈ prodList l₁ l₂ ↔ a ∈ l₁ ∧ b ∈ l₂ := by
  simp [prodList]

theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a ∉ t := (List.nodup_cons.mp hl).1
    have ht : t.Nodup := (List.nodup_cons.mp hl).2
    refine List.nodup_cons.mpr ⟨?_, ih ht⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, heq⟩
    have := hf x a heq
    subst this
    exact ha hx

theorem nodup_prodList {α β : Type} {l₁ : List α} {l₂ : List β}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) : (prodList l₁ l₂).Nodup := by
  induction l₁ with
  | nil => simp [prodList]
  | cons a t ih =>
    have ha : a ∉ t := (List.nodup_cons.mp h₁).1
    have ht : t.Nodup := (List.nodup_cons.mp h₁).2
    simp only [prodList, List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_, ih ht, ?_⟩
    · exact nodup_map_inj (fun _ _ h => (Prod.mk.inj h).2) h₂
    · intro p hp1 q hp2 heq
      subst heq
      simp only [List.mem_map] at hp1
      rcases hp1 with ⟨b, _, rfl⟩
      have : a ∈ t := (mem_prodList.mp hp2).1
      exact ha this

-- =====================================================================
-- 1. Latin Square and Latin Subsquare Definitions
-- =====================================================================

structure LatinSquare (n : Nat) where
  entry : Fin n → Fin n → Fin n
  row_inj : ∀ r c₁ c₂, entry r c₁ = entry r c₂ → c₁ = c₂
  col_inj : ∀ c r₁ r₂, entry r₁ c = entry r₂ c → r₁ = r₂
  row_surj : ∀ r y, ∃ c, entry r c = y
  col_surj : ∀ c y, ∃ r, entry r c = y

structure Subsquare {n : Nat} (L : LatinSquare n) (k : Nat) where
  R : Fin n → Bool
  C : Fin n → Bool
  Y : Fin n → Bool
  card_R : countFin R = k
  card_C : countFin C = k
  card_Y : countFin Y = k
  closed : ∀ r c, R r = true → C c = true → Y (L.entry r c) = true
  sub_row_surj : ∀ r y, R r = true → Y y = true → ∃ c, C c = true ∧ L.entry r c = y
  sub_col_surj : ∀ c y, C c = true → Y y = true → ∃ r, R r = true ∧ L.entry r c = y

def CellDisjoint {n : Nat} {L : LatinSquare n} {k₁ k₂ : Nat}
    (B₁ : Subsquare L k₁) (B₂ : Subsquare L k₂) : Prop :=
  ∀ r c, ¬(B₁.R r = true ∧ B₁.C c = true ∧ B₂.R r = true ∧ B₂.C c = true)

-- =====================================================================
-- 2. THEOREM 1: Classic Half-Order Bound (k < n -> 2 * k <= n)
-- =====================================================================

theorem half_order_bound {n k : Nat} (L : LatinSquare n) (B : Subsquare L k) (hlt : k < n) :
    2 * k ≤ n := by
  let Rbar := (allFin n).filter (fun r => !B.R r)
  let Cbar := (allFin n).filter (fun c => !B.C c)
  let Yset := (allFin n).filter B.Y
  have hRbar_len : Rbar.length = n - k := by
    have := countFin_add_neg B.R
    rw [B.card_R] at this
    change countFin (fun r => !B.R r) = n - k
    omega
  have hCbar_len : Cbar.length = n - k := by
    have := countFin_add_neg B.C
    rw [B.card_C] at this
    change countFin (fun c => !B.C c) = n - k
    omega
  have hY_len : Yset.length = k := B.card_Y
  -- Define f : Fin n × Fin n → Fin n × Fin n sending (r, y) to (r, unique c with L r c = y)
  -- Computably find c by searching allFin n (no classical choice needed!)
  let findCol : Fin n → Fin n → Fin n := fun r y =>
    match (allFin n).find? (fun c => decide (L.entry r c = y)) with
    | some c => c
    | none => ⟨0, by omega⟩
  have hfindCol : ∀ r y, L.entry r (findCol r y) = y := by
    intro r y
    dsimp [findCol]
    cases h : (allFin n).find? (fun c => decide (L.entry r c = y)) with
    | some c =>
      have := List.find?_some h
      exact of_decide_eq_true this
    | none =>
      rcases L.row_surj r y with ⟨c, hc⟩
      have hnone := List.find?_eq_none.mp h c (mem_allFin c)
      simp [hc] at hnone
  let dom := prodList Rbar Yset
  let cod := prodList Rbar Cbar
  let f : Fin n × Fin n → Fin n × Fin n := fun p => (p.1, findCol p.1 p.2)
  have hnd_dom : dom.Nodup :=
    nodup_prodList ((nodup_allFin n).filter _) ((nodup_allFin n).filter _)
  have hmem : ∀ p ∈ dom, f p ∈ cod := by
    intro ⟨r, y⟩ hp
    rcases mem_prodList.mp hp with ⟨hr, hy⟩
    have hr_false : B.R r = false := by
      have := (List.mem_filter.mp hr).2
      cases h : B.R r <;> simp [h] at this ⊢
    have hy_true : B.Y y = true := (List.mem_filter.mp hy).2
    have hcf : B.C (findCol r y) = false := by
      cases hc : B.C (findCol r y) with
      | false => rfl
      | true =>
        rcases B.sub_col_surj (findCol r y) y hc hy_true with ⟨r', hr', heq⟩
        have hcol := L.col_inj (findCol r y) r' r (by rw [heq, hfindCol])
        subst hcol
        rw [hr_false] at hr'
        contradiction
    apply mem_prodList.mpr
    refine ⟨hr, List.mem_filter.mpr ⟨mem_allFin _, ?_⟩⟩
    simp [hcf]
  have hinj : ∀ p₁ ∈ dom, ∀ p₂ ∈ dom, f p₁ = f p₂ → p₁ = p₂ := by
    intro ⟨r₁, y₁⟩ _ ⟨r₂, y₂⟩ _ heq
    have hr : r₁ = r₂ := (Prod.mk.inj heq).1
    have hc : findCol r₁ y₁ = findCol r₂ y₂ := (Prod.mk.inj heq).2
    subst hr
    have hy : y₁ = y₂ := by
      rw [← hfindCol r₁ y₁, hc, hfindCol r₁ y₂]
    subst hy
    rfl
  have hle := nodup_length_le_of_inj dom cod f hnd_dom hmem hinj
  rw [length_prodList, length_prodList, hRbar_len, hCbar_len, hY_len] at hle
  -- (n - k) * k <= (n - k) * (n - k) with n - k > 0
  have hpos : 0 < n - k := by omega
  have hkle : k ≤ n - k := Nat.le_of_mul_le_mul_left hle hpos
  omega

-- =====================================================================
-- 3. THEOREM 2: Geometric Lemma (disjoint blocks satisfy k1 + k2 <= n)
-- =====================================================================

theorem disjoint_card_sum_le {n : Nat} (A B : Fin n → Bool)
    (hdisj : ∀ x, ¬(A x = true ∧ B x = true)) :
    countFin A + countFin B ≤ n := by
  have hsub : ∀ x ∈ (allFin n).filter B, x ∈ (allFin n).filter (fun y => !A y) := by
    intro x hx
    have hBx : B x = true := (List.mem_filter.mp hx).2
    refine List.mem_filter.mpr ⟨mem_allFin x, ?_⟩
    cases hAx : A x with
    | false => rfl
    | true => exact False.elim (hdisj x ⟨hAx, hBx⟩)
  have hle : countFin B ≤ countFin (fun y => !A y) :=
    nodup_length_le_of_inj ((allFin n).filter B) ((allFin n).filter (fun y => !A y)) id
      ((nodup_allFin n).filter _) hsub (fun _ _ _ _ h => h)
  have htot := countFin_add_neg A
  omega

theorem disjoint_blocks_sum_le {n k₁ k₂ : Nat} {L : LatinSquare n}
    (B₁ : Subsquare L k₁) (B₂ : Subsquare L k₂) (hdisj : CellDisjoint B₁ B₂) :
    k₁ + k₂ ≤ n := by
  by_cases hR : ∃ r, B₁.R r = true ∧ B₂.R r = true
  · rcases hR with ⟨r, hr₁, hr₂⟩
    have hCdisj : ∀ c, ¬(B₁.C c = true ∧ B₂.C c = true) := by
      intro c ⟨hc₁, hc₂⟩
      exact hdisj r c ⟨hr₁, hc₁, hr₂, hc₂⟩
    have := disjoint_card_sum_le B₁.C B₂.C hCdisj
    rw [B₁.card_C, B₂.card_C] at this
    exact this
  · have hRdisj : ∀ r, ¬(B₁.R r = true ∧ B₂.R r = true) := by
      intro r hr
      exact hR ⟨r, hr⟩
    have := disjoint_card_sum_le B₁.R B₂.R hRdisj
    rw [B₁.card_R, B₂.card_R] at this
    exact this

-- =====================================================================
-- 4. THEOREM 3: Pairwise 3-Family Exclusion (b_R + b_C + b_Y <= 1)
-- =====================================================================

theorem no_row_and_col_overlap {n k₁ k₂ : Nat} {L : LatinSquare n}
    (B₁ : Subsquare L k₁) (B₂ : Subsquare L k₂) (hdisj : CellDisjoint B₁ B₂) :
    ¬((∃ r, B₁.R r = true ∧ B₂.R r = true) ∧ (∃ c, B₁.C c = true ∧ B₂.C c = true)) := by
  rintro ⟨⟨r, hr₁, hr₂⟩, ⟨c, hc₁, hc₂⟩⟩
  exact hdisj r c ⟨hr₁, hc₁, hr₂, hc₂⟩

theorem no_row_and_sym_overlap {n k₁ k₂ : Nat} {L : LatinSquare n}
    (B₁ : Subsquare L k₁) (B₂ : Subsquare L k₂) (hdisj : CellDisjoint B₁ B₂) :
    ¬((∃ r, B₁.R r = true ∧ B₂.R r = true) ∧ (∃ y, B₁.Y y = true ∧ B₂.Y y = true)) := by
  rintro ⟨⟨r, hr₁, hr₂⟩, ⟨y, hy₁, hy₂⟩⟩
  rcases B₁.sub_row_surj r y hr₁ hy₁ with ⟨c₁, hc₁, heq₁⟩
  rcases B₂.sub_row_surj r y hr₂ hy₂ with ⟨c₂, hc₂, heq₂⟩
  have hc : c₁ = c₂ := L.row_inj r c₁ c₂ (heq₁.trans heq₂.symm)
  subst hc
  exact hdisj r c₁ ⟨hr₁, hc₁, hr₂, hc₂⟩

theorem no_col_and_sym_overlap {n k₁ k₂ : Nat} {L : LatinSquare n}
    (B₁ : Subsquare L k₁) (B₂ : Subsquare L k₂) (hdisj : CellDisjoint B₁ B₂) :
    ¬((∃ c, B₁.C c = true ∧ B₂.C c = true) ∧ (∃ y, B₁.Y y = true ∧ B₂.Y y = true)) := by
  rintro ⟨⟨c, hc₁, hc₂⟩, ⟨y, hy₁, hy₂⟩⟩
  rcases B₁.sub_col_surj c y hc₁ hy₁ with ⟨r₁, hr₁, heq₁⟩
  rcases B₂.sub_col_surj c y hc₂ hy₂ with ⟨r₂, hr₂, heq₂⟩
  have hr : r₁ = r₂ := L.col_inj c r₁ r₂ (heq₁.trans heq₂.symm)
  subst hr
  exact hdisj r₁ c ⟨hr₁, hc₁, hr₂, hc₂⟩

theorem pairwise_at_most_one_family {n k₁ k₂ : Nat} {L : LatinSquare n}
    (B₁ : Subsquare L k₁) (B₂ : Subsquare L k₂) (hdisj : CellDisjoint B₁ B₂)
    (bR bC bY : Nat)
    (hbR : bR = 0 ∨ (bR = 1 ∧ ∃ r, B₁.R r = true ∧ B₂.R r = true))
    (hbC : bC = 0 ∨ (bC = 1 ∧ ∃ c, B₁.C c = true ∧ B₂.C c = true))
    (hbY : bY = 0 ∨ (bY = 1 ∧ ∃ y, B₁.Y y = true ∧ B₂.Y y = true)) :
    bR + bC + bY ≤ 1 := by
  rcases hbR with rfl | ⟨rfl, hR⟩ <;>
  rcases hbC with rfl | ⟨rfl, hC⟩ <;>
  rcases hbY with rfl | ⟨rfl, hY⟩
  · omega
  · omega
  · omega
  · exact False.elim (no_col_and_sym_overlap B₁ B₂ hdisj ⟨hC, hY⟩)
  · omega
  · exact False.elim (no_row_and_sym_overlap B₁ B₂ hdisj ⟨hR, hY⟩)
  · exact False.elim (no_row_and_col_overlap B₁ B₂ hdisj ⟨hR, hC⟩)
  · exact False.elim (no_row_and_col_overlap B₁ B₂ hdisj ⟨hR, hC⟩)

-- =====================================================================
-- 5. THEOREM 4: Partition Sum Identities (Rows, Columns, Symbols)
-- =====================================================================

-- Sum of f over a list
def sumList {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldr (fun a acc => f a + acc) 0

theorem sumList_const {α : Type} (l : List α) (c : Nat) :
    sumList l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih =>
    simp only [sumList, List.foldr_cons, List.length_cons]
    change c + sumList t (fun _ => c) = (t.length + 1) * c
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem sumList_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumList, List.foldr_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    change f a + sumList t f = g a + sumList t g
    omega

theorem sumList_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    sumList l₁ (fun a => sumList l₂ (fun b => f a b)) =
    sumList l₂ (fun b => sumList l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    simp only [sumList, List.foldr_nil]
    have hzero : ∀ l : List β, sumList l (fun _ => 0) = 0 := by
      intro l; rw [sumList_const]; simp
    exact (hzero l₂).symm
  | cons a t ih =>
    simp only [sumList, List.foldr_cons]
    change sumList l₂ (fun b => f a b) + sumList t (fun a' => sumList l₂ (fun b => f a' b)) =
      sumList l₂ (fun b => f a b + sumList t (fun a' => f a' b))
    rw [ih]
    have hadd : ∀ (l : List β) (g₁ g₂ : β → Nat),
        sumList l g₁ + sumList l g₂ = sumList l (fun b => g₁ b + g₂ b) := by
      intro l g₁ g₂
      induction l with
      | nil => simp [sumList]
      | cons b tb ihb =>
        simp only [sumList, List.foldr_cons]
        change g₁ b + sumList tb g₁ + (g₂ b + sumList tb g₂) =
          (g₁ b + g₂ b) + sumList tb (fun b' => g₁ b' + g₂ b')
        omega
    exact hadd l₂ (fun b => f a b) (fun b => sumList t (fun a' => f a' b))

theorem sumList_bool_eq_count {n : Nat} (p : Fin n → Bool) :
    sumList (allFin n) (fun x => if p x then 1 else 0) = countFin p := by
  unfold countFin
  have h : ∀ (l : List (Fin n)),
      sumList l (fun x => if p x then 1 else 0) = (l.filter p).length := by
    intro l
    induction l with
    | nil => simp [sumList]
    | cons a t ih =>
      simp only [sumList, List.foldr_cons, List.filter]
      change (if p a then 1 else 0) + sumList t (fun x => if p x then 1 else 0) = _
      cases hp : p a <;> simp [ih] <;> omega
  exact h (allFin n)

structure SquaredPartition {n m : Nat} (L : LatinSquare n) (k : Fin m → Nat) where
  block : (t : Fin m) → Subsquare L (k t)
  -- Every cell (r, c) belongs to a unique block t
  cover_unique : ∀ r c, ∃ t₀ : Fin m,
    ((block t₀).R r = true ∧ (block t₀).C c = true) ∧
    (∀ t : Fin m, (block t).R r = true ∧ (block t).C c = true → t = t₀)

theorem cover_sum_one {n m : Nat} {L : LatinSquare n} {k : Fin m → Nat}
    (P : SquaredPartition L k) (r c : Fin n) :
    sumList (allFin m) (fun t => if (P.block t).R r && (P.block t).C c then 1 else 0) = 1 := by
  rcases P.cover_unique r c with ⟨t₀, ⟨hr₀, hc₀⟩, huniq⟩
  have hgen : ∀ (l : List (Fin m)), l.Nodup →
      sumList l (fun t => if (P.block t).R r && (P.block t).C c then 1 else 0) =
      if t₀ ∈ l then 1 else 0 := by
    intro l hnd
    induction l with
    | nil => simp [sumList]
    | cons a tail ih =>
      have ha : a ∉ tail := (List.nodup_cons.mp hnd).1
      have htail := ih (List.nodup_cons.mp hnd).2
      simp only [sumList, List.foldr_cons]
      change (if (P.block a).R r && (P.block a).C c then 1 else 0) +
        sumList tail (fun t => if (P.block t).R r && (P.block t).C c then 1 else 0) = _
      rw [htail]
      by_cases hta : a = t₀
      · subst hta
        simp [hr₀, hc₀, ha]
      · have hcond : ((P.block a).R r && (P.block a).C c) = false := by
          cases h1 : (P.block a).R r <;> cases h2 : (P.block a).C c <;> simp
          exact False.elim (hta (huniq a ⟨h1, h2⟩))
        have hmem : (t₀ ∈ a :: tail) ↔ (t₀ ∈ tail) := by
          simp [Ne.symm hta]
        simp [hcond, hmem]
  rw [hgen (allFin m) (nodup_allFin m)]
  simp [mem_allFin t₀]

theorem row_sum_eq_n {n m : Nat} {L : LatinSquare n} {k : Fin m → Nat}
    (P : SquaredPartition L k) (r : Fin n) :
    sumList (allFin m) (fun t => if (P.block t).R r then k t else 0) = n := by
  -- Double count cells (r, c) over c in Fin n and t in Fin m
  have h1 : sumList (allFin n) (fun c =>
      sumList (allFin m) (fun t => if (P.block t).R r && (P.block t).C c then 1 else 0)) = n := by
    rw [sumList_congr _ _ (fun _ => 1) (fun c _ => cover_sum_one P r c)]
    rw [sumList_const, length_allFin, Nat.mul_one]
  rw [sumList_swap] at h1
  refine Eq.trans ?_ h1
  apply sumList_congr
  intro t _
  cases hRr : (P.block t).R r with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [sumList_const]; simp
  | true =>
    simp only [Bool.true_and, ↓reduceIte]
    rw [sumList_bool_eq_count, (P.block t).card_C]

theorem col_sum_eq_n {n m : Nat} {L : LatinSquare n} {k : Fin m → Nat}
    (P : SquaredPartition L k) (c : Fin n) :
    sumList (allFin m) (fun t => if (P.block t).C c then k t else 0) = n := by
  have h1 : sumList (allFin n) (fun r =>
      sumList (allFin m) (fun t => if (P.block t).R r && (P.block t).C c then 1 else 0)) = n := by
    rw [sumList_congr _ _ (fun _ => 1) (fun r _ => cover_sum_one P r c)]
    rw [sumList_const, length_allFin, Nat.mul_one]
  rw [sumList_swap] at h1
  refine Eq.trans ?_ h1
  apply sumList_congr
  intro t _
  cases hCc : (P.block t).C c with
  | false =>
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [sumList_const]; simp
  | true =>
    simp only [Bool.and_true, ↓reduceIte]
    rw [sumList_bool_eq_count, (P.block t).card_R]

theorem sym_sum_eq_n {n m : Nat} {L : LatinSquare n} {k : Fin m → Nat}
    (P : SquaredPartition L k) (y : Fin n) :
    sumList (allFin m) (fun t => if (P.block t).Y y then k t else 0) = n := by
  -- For each row r, let c(r) be the unique col with L.entry r c(r) = y.
  -- Double count pairs (r, t) where cell (r, c(r)) lies in block t!
  let findCol : Fin n → Fin n := fun r =>
    match (allFin n).find? (fun c => decide (L.entry r c = y)) with
    | some c => c
    | none => r
  have hfindCol : ∀ r, L.entry r (findCol r) = y := by
    intro r
    dsimp [findCol]
    cases h : (allFin n).find? (fun c => decide (L.entry r c = y)) with
    | some c =>
      have hsat := List.find?_some h
      exact of_decide_eq_true hsat
    | none =>
      rcases L.row_surj r y with ⟨c, hc⟩
      have hnone := List.find?_eq_none.mp h c (mem_allFin c)
      simp [hc] at hnone
  have h1 : sumList (allFin n) (fun r =>
      sumList (allFin m) (fun t =>
        if (P.block t).R r && (P.block t).C (findCol r) then 1 else 0)) = n := by
    rw [sumList_congr _ _ (fun _ => 1) (fun r _ => cover_sum_one P r (findCol r))]
    rw [sumList_const, length_allFin, Nat.mul_one]
  rw [sumList_swap] at h1
  refine Eq.trans ?_ h1
  apply sumList_congr
  intro t _
  -- Key equivalence: (B_t.R r && B_t.C (findCol r)) = (B_t.Y y && B_t.R r)
  have hiff : ∀ r, ((P.block t).R r && (P.block t).C (findCol r)) = ((P.block t).Y y && (P.block t).R r) := by
    intro r
    cases hRr : (P.block t).R r with
    | false => simp
    | true =>
      cases hYy : (P.block t).Y y with
      | true =>
        simp only [Bool.true_and]
        rcases (P.block t).sub_row_surj r y hRr hYy with ⟨c, hc, heq⟩
        have hceq : findCol r = c := L.row_inj r (findCol r) c ((hfindCol r).trans heq.symm)
        rw [hceq, hc]
      | false =>
        simp only [Bool.true_and, Bool.false_and]
        cases hCc : (P.block t).C (findCol r) with
        | false => rfl
        | true =>
          have := (P.block t).closed r (findCol r) hRr hCc
          rw [hfindCol r, hYy] at this
          contradiction
  rw [sumList_congr (allFin n) _ (fun r => if (P.block t).Y y && (P.block t).R r then 1 else 0)
        (fun r _ => by rw [hiff r])]
  cases hYy : (P.block t).Y y with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [sumList_const]; simp
  | true =>
    simp only [Bool.true_and, ↓reduceIte]
    rw [sumList_bool_eq_count, (P.block t).card_R]

-- =====================================================================
-- 6. THEOREM 5: Farkas Certificate Soundness (Integer Arithmetic)
-- =====================================================================

def sumInt {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldr (fun a acc => f a + acc) 0

theorem sumInt_nonneg {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumInt l f := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih =>
    simp only [sumInt, List.foldr_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    change 0 ≤ f a + sumInt t f
    omega

theorem sumInt_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) : sumInt l f = sumInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumInt, List.foldr_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    change f a + sumInt t f = g a + sumInt t g
    omega

theorem sumInt_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Int) :
    sumInt l₁ (fun a => sumInt l₂ (fun b => f a b)) =
    sumInt l₂ (fun b => sumInt l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    simp only [sumInt, List.foldr_nil]
    have hzero : ∀ l : List β, sumInt l (fun _ => 0) = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons _ t iht =>
        simp only [sumInt, List.foldr_cons]
        change 0 + sumInt t (fun _ => 0) = 0
        omega
    exact (hzero l₂).symm
  | cons a t ih =>
    simp only [sumInt, List.foldr_cons]
    change sumInt l₂ (fun b => f a b) + sumInt t (fun a' => sumInt l₂ (fun b => f a' b)) =
      sumInt l₂ (fun b => f a b + sumInt t (fun a' => f a' b))
    rw [ih]
    have hadd : ∀ (l : List β) (g₁ g₂ : β → Int),
        sumInt l g₁ + sumInt l g₂ = sumInt l (fun b => g₁ b + g₂ b) := by
      intro l g₁ g₂
      induction l with
      | nil => simp [sumInt]
      | cons b tb ihb =>
        simp only [sumInt, List.foldr_cons]
        change g₁ b + sumInt tb g₁ + (g₂ b + sumInt tb g₂) =
          (g₁ b + g₂ b) + sumInt tb (fun b' => g₁ b' + g₂ b')
        omega
    exact hadd l₂ (fun b => f a b) (fun b => sumInt t (fun a' => f a' b))

theorem sumInt_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    c * sumInt l f = sumInt l (fun a => c * f a) := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih =>
    simp only [sumInt, List.foldr_cons]
    change c * (f a + sumInt t f) = c * f a + sumInt t (fun a' => c * f a')
    rw [Int.mul_add, ih]

theorem sumInt_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    sumInt l f * c = sumInt l (fun a => f a * c) := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih =>
    simp only [sumInt, List.foldr_cons]
    change (f a + sumInt t f) * c = f a * c + sumInt t (fun a' => f a' * c)
    rw [Int.add_mul, ih]

theorem farkas_soundness {m ns : Nat}
    (k : Fin m → Int)
    (inc : Fin m → Fin ns → Bool)
    (y : Fin m → Int)
    (hdual : ∀ s : Fin ns, 0 ≤ sumInt (allFin m) (fun i => if inc i s then y i else 0))
    (hobj : sumInt (allFin m) (fun i => k i * y i) < 0) :
    ¬∃ x : Fin ns → Int,
      (∀ s, 0 ≤ x s) ∧
      (∀ i, sumInt (allFin ns) (fun s => if inc i s then x s else 0) = k i) := by
  rintro ⟨x, hx_nonneg, hx_eq⟩
  have h1 : sumInt (allFin m) (fun i => k i * y i) =
      sumInt (allFin ns) (fun s => x s * sumInt (allFin m) (fun i => if inc i s then y i else 0)) := by
    calc sumInt (allFin m) (fun i => k i * y i)
        = sumInt (allFin m) (fun i => sumInt (allFin ns) (fun s => if inc i s then x s else 0) * y i) := by
          apply sumInt_congr; intro i _; rw [hx_eq i]
      _ = sumInt (allFin m) (fun i => sumInt (allFin ns) (fun s => (if inc i s then x s else 0) * y i)) := by
          apply sumInt_congr; intro i _; exact sumInt_mul_right _ _ _
      _ = sumInt (allFin ns) (fun s => sumInt (allFin m) (fun i => (if inc i s then x s else 0) * y i)) :=
          sumInt_swap _ _ _
      _ = sumInt (allFin ns) (fun s => sumInt (allFin m) (fun i => x s * (if inc i s then y i else 0))) := by
          apply sumInt_congr; intro s _
          apply sumInt_congr; intro i _
          cases inc i s <;> simp
      _ = sumInt (allFin ns) (fun s => x s * sumInt (allFin m) (fun i => if inc i s then y i else 0)) := by
          apply sumInt_congr; intro s _; exact (sumInt_mul_left _ _ _).symm
  have h2 : 0 ≤ sumInt (allFin ns) (fun s => x s * sumInt (allFin m) (fun i => if inc i s then y i else 0)) := by
    apply sumInt_nonneg
    intro s _
    exact Int.mul_nonneg (hx_nonneg s) (hdual s)
  omega

-- =====================================================================
-- 7. THEOREM 6: 3-Family Pairwise-Capacity Farkas Soundness
-- =====================================================================

theorem sumInt_add {α : Type} (l : List α) (f g : α → Int) :
    sumInt l (fun a => f a + g a) = sumInt l f + sumInt l g := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih =>
    simp only [sumInt, List.foldr_cons]
    change (f a + g a) + sumInt t (fun x => f x + g x) = (f a + sumInt t f) + (g a + sumInt t g)
    omega

theorem sumInt_le_sumInt {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) : sumInt l f ≤ sumInt l g := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih =>
    simp only [sumInt, List.foldr_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    change f a + sumInt t f ≤ g a + sumInt t g
    omega

theorem farkas_3fam_soundness {m ns : Nat}
    (k : Fin m → Int)
    (cap : Fin m → Fin m → Int)
    (inc : Fin m → Fin ns → Bool)
    (α : Fin m → Int)
    (β : Fin m → Fin m → Int)
    (hβ : ∀ i j : Fin m, i.val < j.val → 0 ≤ β i j)
    (hdual : ∀ s : Fin ns,
      0 ≤ sumInt (allFin m) (fun i => if inc i s then α i else 0) +
          sumInt (allFin m) (fun i =>
            sumInt (allFin m) (fun j =>
              if decide (i.val < j.val) && inc i s && inc j s then β i j else 0)))
    (hobj : 3 * sumInt (allFin m) (fun i => k i * α i) +
            sumInt (allFin m) (fun i =>
              sumInt (allFin m) (fun j =>
                if decide (i.val < j.val) then cap i j * β i j else 0)) < 0) :
    ¬∃ X : Fin ns → Int,
      (∀ s, 0 ≤ X s) ∧
      (∀ i, sumInt (allFin ns) (fun s => if inc i s then X s else 0) = 3 * k i) ∧
      (∀ i j : Fin m, i.val < j.val →
        sumInt (allFin ns) (fun s => if inc i s && inc j s then X s else 0) ≤ cap i j) := by
  rintro ⟨X, hX_nonneg, hX_deg, hX_pair⟩
  -- Nonnegative weighted sum of dual inequalities over s in Fin ns:
  have hnonneg : 0 ≤ sumInt (allFin ns) (fun s =>
      X s * (sumInt (allFin m) (fun i => if inc i s then α i else 0) +
             sumInt (allFin m) (fun i =>
               sumInt (allFin m) (fun j =>
                 if decide (i.val < j.val) && inc i s && inc j s then β i j else 0)))) := by
    apply sumInt_nonneg
    intro s _
    exact Int.mul_nonneg (hX_nonneg s) (hdual s)
  -- Split into linear (alpha) part and pairwise (beta) part
  have hsplit : sumInt (allFin ns) (fun s =>
      X s * (sumInt (allFin m) (fun i => if inc i s then α i else 0) +
             sumInt (allFin m) (fun i =>
               sumInt (allFin m) (fun j =>
                 if decide (i.val < j.val) && inc i s && inc j s then β i j else 0)))) =
      sumInt (allFin ns) (fun s => X s * sumInt (allFin m) (fun i => if inc i s then α i else 0)) +
      sumInt (allFin ns) (fun s => X s * sumInt (allFin m) (fun i =>
        sumInt (allFin m) (fun j =>
          if decide (i.val < j.val) && inc i s && inc j s then β i j else 0))) := by
    rw [← sumInt_add]
    apply sumInt_congr; intro s _; exact Int.mul_add _ _ _
  -- Evaluate linear (alpha) part = 3 * sum_i k_i * alpha_i
  have hlin : sumInt (allFin ns) (fun s => X s * sumInt (allFin m) (fun i => if inc i s then α i else 0)) =
      3 * sumInt (allFin m) (fun i => k i * α i) := by
    calc sumInt (allFin ns) (fun s => X s * sumInt (allFin m) (fun i => if inc i s then α i else 0))
        = sumInt (allFin ns) (fun s => sumInt (allFin m) (fun i => X s * (if inc i s then α i else 0))) := by
          apply sumInt_congr; intro s _; exact sumInt_mul_left _ _ _
      _ = sumInt (allFin m) (fun i => sumInt (allFin ns) (fun s => X s * (if inc i s then α i else 0))) :=
          sumInt_swap _ _ _
      _ = sumInt (allFin m) (fun i => sumInt (allFin ns) (fun s => (if inc i s then X s else 0) * α i)) := by
          apply sumInt_congr; intro i _
          apply sumInt_congr; intro s _
          cases inc i s <;> simp
      _ = sumInt (allFin m) (fun i => sumInt (allFin ns) (fun s => if inc i s then X s else 0) * α i) := by
          apply sumInt_congr; intro i _; exact (sumInt_mul_right _ _ _).symm
      _ = sumInt (allFin m) (fun i => (3 * k i) * α i) := by
          apply sumInt_congr; intro i _; rw [hX_deg i]
      _ = sumInt (allFin m) (fun i => 3 * (k i * α i)) := by
          apply sumInt_congr; intro i _; exact Int.mul_assoc 3 (k i) (α i)
      _ = 3 * sumInt (allFin m) (fun i => k i * α i) := (sumInt_mul_left _ _ _).symm
  -- Upper bound pairwise (beta) part <= sum_{i<j} cap(i,j) * beta(i,j)
  have hpair_eq : sumInt (allFin ns) (fun s => X s * sumInt (allFin m) (fun i =>
        sumInt (allFin m) (fun j =>
          if decide (i.val < j.val) && inc i s && inc j s then β i j else 0))) =
      sumInt (allFin m) (fun i =>
        sumInt (allFin m) (fun j =>
          if decide (i.val < j.val) then
            sumInt (allFin ns) (fun s => if inc i s && inc j s then X s else 0) * β i j
          else 0)) := by
    calc sumInt (allFin ns) (fun s => X s * sumInt (allFin m) (fun i =>
            sumInt (allFin m) (fun j =>
              if decide (i.val < j.val) && inc i s && inc j s then β i j else 0)))
        = sumInt (allFin ns) (fun s => sumInt (allFin m) (fun i =>
            X s * sumInt (allFin m) (fun j =>
              if decide (i.val < j.val) && inc i s && inc j s then β i j else 0))) := by
          apply sumInt_congr; intro s _; exact sumInt_mul_left _ _ _
      _ = sumInt (allFin m) (fun i => sumInt (allFin ns) (fun s =>
            X s * sumInt (allFin m) (fun j =>
              if decide (i.val < j.val) && inc i s && inc j s then β i j else 0))) :=
          sumInt_swap _ _ _
      _ = sumInt (allFin m) (fun i => sumInt (allFin ns) (fun s =>
            sumInt (allFin m) (fun j =>
              X s * (if decide (i.val < j.val) && inc i s && inc j s then β i j else 0)))) := by
          apply sumInt_congr; intro i _
          apply sumInt_congr; intro s _
          exact sumInt_mul_left _ _ _
      _ = sumInt (allFin m) (fun i => sumInt (allFin m) (fun j =>
            sumInt (allFin ns) (fun s =>
              X s * (if decide (i.val < j.val) && inc i s && inc j s then β i j else 0)))) := by
          apply sumInt_congr; intro i _
          exact sumInt_swap _ _ _
      _ = sumInt (allFin m) (fun i => sumInt (allFin m) (fun j =>
            if decide (i.val < j.val) then
              sumInt (allFin ns) (fun s => if inc i s && inc j s then X s else 0) * β i j
            else 0)) := by
          apply sumInt_congr; intro i _
          apply sumInt_congr; intro j _
          by_cases hij : i.val < j.val
          · simp only [decide_eq_true hij, Bool.true_and, ↓reduceIte]
            rw [sumInt_mul_right]
            apply sumInt_congr; intro s _
            cases inc i s <;> cases inc j s <;> simp
          · simp only [decide_eq_false hij, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
            have hz : ∀ l : List (Fin ns), sumInt l (fun _ => (0 : Int)) = 0 := by
              intro l; induction l with
              | nil => rfl
              | cons _ t iht =>
                simp only [sumInt, List.foldr_cons]
                change 0 + sumInt t (fun _ => 0) = 0; omega
            exact hz (allFin ns)
  have hpair_le : sumInt (allFin m) (fun i =>
        sumInt (allFin m) (fun j =>
          if decide (i.val < j.val) then
            sumInt (allFin ns) (fun s => if inc i s && inc j s then X s else 0) * β i j
          else 0)) ≤
      sumInt (allFin m) (fun i =>
        sumInt (allFin m) (fun j =>
          if decide (i.val < j.val) then cap i j * β i j else 0)) := by
    apply sumInt_le_sumInt; intro i _
    apply sumInt_le_sumInt; intro j _
    by_cases hij : i.val < j.val
    · simp only [decide_eq_true hij, ↓reduceIte]
      exact Int.mul_le_mul_of_nonneg_right (hX_pair i j hij) (hβ i j hij)
    · simp only [decide_eq_false hij, Bool.false_eq_true, ↓reduceIte]
      exact Int.le_refl 0
  omega

#print axioms half_order_bound
#print axioms disjoint_blocks_sum_le
#print axioms pairwise_at_most_one_family
#print axioms row_sum_eq_n
#print axioms col_sum_eq_n
#print axioms sym_sum_eq_n
#print axioms farkas_soundness
#print axioms farkas_3fam_soundness

end FarrSquaredLatin

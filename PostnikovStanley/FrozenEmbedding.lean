module

public import Mathlib.Data.Fin.SuccPred
public import PostnikovStanley.Polynomial

/-!
# Frozen-Entry Bruhat Interval Isomorphism and SCNP Inheritance

This file establishes a general, reusable reduction engine for strong Bruhat intervals and
Postnikov–Stanley polynomials:

1. **Permutation patterns**: standard `ContainsPattern`, `pattern4231`, `pattern1324`, and
   left-reversal duality `containsPattern_revLeft_iff`.
2. **Frozen-Entry Lemma (`frozen_entry_of_rankLe`)**: if `u ≤ z ≤ w` in strong Bruhat order,
   `u q = w q`, and `#{i < q | u i > u q} = #{i < q | w i > w q}`, then `z q = w q` and
   `#{i < q | z i > z q} = #{i < q | w i > w q}`.
3. **General Frozen-Entry Bruhat Interval Isomorphism (`FrozenData.chainEquiv`)**:
   whenever `u, w ∈ S_n` restrict on active positions `ePos : Fin m ↪o Fin n` and active values
   `eVal : Fin m ↪o Fin n` to `u', w' ∈ S_m` while every inactive position `q ∉ range ePos` is
   frozen, the saturated chains satisfy `SaturatedChain u w ≃ SaturatedChain u' w'` with steps
   corresponding via `(a, b) ↔ (ePos a, ePos b)`.
4. **SCNP Inheritance (`FrozenData.not_hasSCNP`, `FrozenData.not_hasSupportSCNP`)**: setting the
   inactive polynomial variables to zero projects both monomial supports and real Newton polytopes
   onto a supporting face, proving `HasSCNP u w → HasSCNP u' w'` and
   `HasSupportSCNP u w → HasSupportSCNP u' w'` for arbitrary intervals `[u', w']`.
5. **Single-Entry Insertion Corollaries**: `bruhatLe_and_not_hasSCNP_of_frozen_insert`,
   `bruhatLe_and_not_hasSupportSCNP_of_frozen_insert`, and automatic boundary inheritance for
   prepending (`q = 0`), appending (`q = last`), inserting the minimum (`v = 0`), and inserting the
   maximum (`v = last`), giving a partial result toward Shah
   (`arXiv:2611.37903v1`, Open Problem 1).
-/

set_option autoImplicit false

@[expose] public section

namespace PostnikovStanley

open scoped BigOperators

section Patterns

/-- Standard permutation pattern containment: `w ∈ S_n` contains `π ∈ S_k` if there is a strictly
increasing sequence of positions `e : Fin k ↪o Fin n` on which `w ∘ e` has the same relative order
as `π`. -/
def ContainsPattern {n k : ℕ} (w : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin k)) : Prop :=
  ∃ e : Fin k ↪o Fin n, ∀ i j : Fin k, w (e i) < w (e j) ↔ π i < π j

/-- The permutation `4231` in `S_4` (0-indexed: `0 ↦ 3, 1 ↦ 1, 2 ↦ 2, 3 ↦ 0`). -/
def pattern4231 : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) (3 : Fin 4)

/-- The permutation `1324` in `S_4` (0-indexed: `0 ↦ 0, 1 ↦ 2, 2 ↦ 1, 3 ↦ 3`). -/
def pattern1324 : Equiv.Perm (Fin 4) :=
  Equiv.swap (1 : Fin 4) (2 : Fin 4)

lemma revLeft_pattern4231 : revLeft pattern4231 = pattern1324 := by
  decide

lemma containsPattern_revLeft_iff {n k : ℕ} {w : Equiv.Perm (Fin n)} {π : Equiv.Perm (Fin k)} :
    ContainsPattern (revLeft w) (revLeft π) ↔ ContainsPattern w π := by
  constructor <;> rintro ⟨e, he⟩ <;> refine ⟨e, fun i j => ?_⟩
  · have h := he j i
    simp only [revLeft_apply, Fin.rev_lt_rev] at h
    exact h
  · simp only [revLeft_apply, Fin.rev_lt_rev]
    exact he j i

lemma containsPattern_4231_iff {n : ℕ} {w : Equiv.Perm (Fin n)} :
    ContainsPattern w pattern4231 ↔
      ∃ i₁ i₂ i₃ i₄ : Fin n,
        i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧
        w i₄ < w i₂ ∧ w i₂ < w i₃ ∧ w i₃ < w i₁ := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e 0, e 1, e 2, e 3,
      e.lt_iff_lt.mpr (by decide), e.lt_iff_lt.mpr (by decide), e.lt_iff_lt.mpr (by decide),
      (he 3 1).mpr (by decide), (he 1 2).mpr (by decide), (he 2 0).mpr (by decide)⟩
  · rintro ⟨i₁, i₂, i₃, i₄, h12, h23, h34, h42, h23v, h31⟩
    let f : Fin 4 → Fin n
      | 0 => i₁
      | 1 => i₂
      | 2 => i₃
      | 3 => i₄
    have hf_strict : StrictMono f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp [f] at *
      all_goals first
        | exact h12
        | exact h23
        | exact h34
        | exact lt_trans h12 h23
        | exact lt_trans h23 h34
        | exact lt_trans h12 (lt_trans h23 h34)
        | (exfalso; revert hab; decide)
    refine ⟨OrderEmbedding.ofStrictMono f hf_strict, fun a b => ?_⟩
    fin_cases a <;> fin_cases b <;> dsimp [f, pattern4231] <;> constructor <;> intro h
    all_goals first
      | exact absurd h (lt_irrefl _)
      | decide
      | exact h42
      | exact h23v
      | exact h31
      | exact lt_trans h42 h23v
      | exact lt_trans h23v h31
      | exact lt_trans h42 (lt_trans h23v h31)
      | exact absurd h (not_lt.mpr (le_of_lt h42))
      | exact absurd h (not_lt.mpr (le_of_lt h23v))
      | exact absurd h (not_lt.mpr (le_of_lt h31))
      | exact absurd h (not_lt.mpr (le_of_lt (lt_trans h42 h23v)))
      | exact absurd h (not_lt.mpr (le_of_lt (lt_trans h23v h31)))
      | exact absurd h (not_lt.mpr (le_of_lt (lt_trans h42 (lt_trans h23v h31))))
      | (exfalso; revert h; decide)

end Patterns

section FrozenEntryLemma

/-- Number of entries strictly left of position `q` whose value is strictly greater than `u q`. -/
def leftGreaterCount {n : ℕ} (u : Equiv.Perm (Fin n)) (q : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i < q ∧ u q < u i).card

private def rankBefore {n : ℕ} (u : Equiv.Perm (Fin n)) (q v : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i < q ∧ v ≤ u i).card

private def rankStrict {n : ℕ} (u : Equiv.Perm (Fin n)) (q v : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i ≤ q ∧ v < u i).card

private def rankBeforeStrict {n : ℕ} (u : Equiv.Perm (Fin n)) (q v : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i < q ∧ v < u i).card

private lemma rankBefore_le_of_rankLe {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (h : RankLe u w) (q v : Fin n) : rankBefore u q v ≤ rankBefore w q v := by
  by_cases hq : q.1 = 0
  · have h0 : ∀ i : Fin n, ¬ (i < q) := fun i hi => by have : i.1 < q.1 := hi; omega
    simp [rankBefore, h0]
  · let q' : Fin n := ⟨q.1 - 1, by omega⟩
    have hiff : ∀ i : Fin n, i < q ↔ i ≤ q' := fun i => by
      simp only [Fin.lt_def, Fin.le_def, q']; omega
    simpa [rankBefore, rankCount, hiff] using h q' v

private lemma rankStrict_le_of_rankLe {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (h : RankLe u w) (q v : Fin n) : rankStrict u q v ≤ rankStrict w q v := by
  by_cases hv : v.1 + 1 < n
  · let v' : Fin n := ⟨v.1 + 1, hv⟩
    have hiff : ∀ x : Fin n, v < x ↔ v' ≤ x := fun x => by
      simp only [Fin.lt_def, Fin.le_def, v']; omega
    simpa [rankStrict, rankCount, hiff] using h q v'
  · have h0 : ∀ x : Fin n, ¬ (v < x) := fun x hx => by have : v.1 < x.1 := hx; have := x.2; omega
    simp [rankStrict, h0]

private lemma rankBeforeStrict_le_of_rankLe {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (h : RankLe u w) (q v : Fin n) : rankBeforeStrict u q v ≤ rankBeforeStrict w q v := by
  by_cases hq : q.1 = 0
  · have h0 : ∀ i : Fin n, ¬ (i < q) := fun i hi => by have : i.1 < q.1 := hi; omega
    simp [rankBeforeStrict, h0]
  · by_cases hv : v.1 + 1 < n
    · let q' : Fin n := ⟨q.1 - 1, by omega⟩
      let v' : Fin n := ⟨v.1 + 1, hv⟩
      have hiff1 : ∀ i : Fin n, i < q ↔ i ≤ q' := fun i => by
        simp only [Fin.lt_def, Fin.le_def, q']; omega
      have hiff2 : ∀ x : Fin n, v < x ↔ v' ≤ x := fun x => by
        simp only [Fin.lt_def, Fin.le_def, v']; omega
      simpa [rankBeforeStrict, rankCount, hiff1, hiff2] using h q' v'
    · have h0 : ∀ x : Fin n, ¬ (v < x) := fun x hx => by have : v.1 < x.1 := hx; have := x.2; omega
      simp [rankBeforeStrict, h0]

private lemma rankCount_eq_rankBefore_add {n : ℕ} (u : Equiv.Perm (Fin n)) (q v : Fin n) :
    rankCount u q v = rankBefore u q v + if v ≤ u q then 1 else 0 := by
  by_cases hv : v ≤ u q
  · rw [ite_eq_left hv]
    have hset : (Finset.univ.filter fun i : Fin n => i ≤ q ∧ v ≤ u i) =
        insert q (Finset.univ.filter fun i : Fin n => i < q ∧ v ≤ u i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hiq, hvi⟩
        rcases eq_or_lt_of_le hiq with rfl | hlt
        · left; rfl
        · right; exact ⟨hlt, hvi⟩
      · rintro (rfl | ⟨hlt, hvi⟩)
        · exact ⟨le_rfl, hv⟩
        · exact ⟨le_of_lt hlt, hvi⟩
    have hnot : q ∉ Finset.univ.filter fun i : Fin n => i < q ∧ v ≤ u i := by simp
    rw [rankCount, hset, Finset.card_insert_of_notMem hnot, rankBefore]
  · rw [ite_eq_right hv, add_zero]
    rw [rankCount, rankBefore]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hiq, hvi⟩
      exact ⟨lt_of_le_of_ne hiq (fun heq => hv (heq ▸ hvi)), hvi⟩
    · rintro ⟨hlt, hvi⟩
      exact ⟨le_of_lt hlt, hvi⟩

private lemma rankStrict_eq_rankBeforeStrict_add {n : ℕ} (u : Equiv.Perm (Fin n)) (q v : Fin n) :
    rankStrict u q v = rankBeforeStrict u q v + if v < u q then 1 else 0 := by
  by_cases hv : v < u q
  · rw [ite_eq_left hv]
    have hset : (Finset.univ.filter fun i : Fin n => i ≤ q ∧ v < u i) =
        insert q (Finset.univ.filter fun i : Fin n => i < q ∧ v < u i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hiq, hvi⟩
        rcases eq_or_lt_of_le hiq with rfl | hlt
        · left; rfl
        · right; exact ⟨hlt, hvi⟩
      · rintro (rfl | ⟨hlt, hvi⟩)
        · exact ⟨le_rfl, hv⟩
        · exact ⟨le_of_lt hlt, hvi⟩
    have hnot : q ∉ Finset.univ.filter fun i : Fin n => i < q ∧ v < u i := by simp
    rw [rankStrict, hset, Finset.card_insert_of_notMem hnot, rankBeforeStrict]
  · rw [ite_eq_right hv, add_zero]
    rw [rankStrict, rankBeforeStrict]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hiq, hvi⟩
      exact ⟨lt_of_le_of_ne hiq (fun heq => hv (heq ▸ hvi)), hvi⟩
    · rintro ⟨hlt, hvi⟩
      exact ⟨le_of_lt hlt, hvi⟩

private lemma rankBefore_eq_leftGreaterCount {n : ℕ} (u : Equiv.Perm (Fin n)) (q : Fin n) :
    rankBefore u q (u q) = leftGreaterCount u q := by
  rw [rankBefore, leftGreaterCount]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hiq, hle⟩
    exact ⟨hiq, lt_of_le_of_ne hle (fun heq => (ne_of_lt hiq) (u.injective heq.symm))⟩
  · rintro ⟨hiq, hlt⟩
    exact ⟨hiq, le_of_lt hlt⟩

/-- **Frozen-Entry Lemma**: if `RankLe u z`, `RankLe z w`, `u q = w q`, and
`leftGreaterCount u q = leftGreaterCount w q`, then `z q = w q` and
`leftGreaterCount z q = leftGreaterCount w q`. -/
theorem frozen_entry_of_rankLe {n : ℕ} {u z w : Equiv.Perm (Fin n)} {q : Fin n}
    (huz : RankLe u z) (hzw : RankLe z w)
    (heq : u q = w q) (hlg : leftGreaterCount u q = leftGreaterCount w q) :
    z q = w q ∧ leftGreaterCount z q = leftGreaterCount w q := by
  let v := w q
  have huq : u q = v := heq
  have h1 := huz q v
  have h2 := hzw q v
  have h3 := rankBefore_le_of_rankLe huz q v
  have h4 := rankBefore_le_of_rankLe hzw q v
  have h5 := rankStrict_le_of_rankLe huz q v
  have h6 := rankStrict_le_of_rankLe hzw q v
  have h7 := rankBeforeStrict_le_of_rankLe huz q v
  have h8 := rankBeforeStrict_le_of_rankLe hzw q v
  have hrc_u : rankCount u q v = leftGreaterCount u q + 1 := by
    rw [rankCount_eq_rankBefore_add, ← huq, rankBefore_eq_leftGreaterCount, ite_eq_left le_rfl]
  have hrc_w : rankCount w q v = leftGreaterCount w q + 1 := by
    rw [rankCount_eq_rankBefore_add, show v = w q from rfl, rankBefore_eq_leftGreaterCount,
      ite_eq_left le_rfl]
  have hrb_u : rankBefore u q v = leftGreaterCount u q := by
    rw [← huq, rankBefore_eq_leftGreaterCount]
  have hrb_w : rankBefore w q v = leftGreaterCount w q := by
    rw [show v = w q from rfl, rankBefore_eq_leftGreaterCount]
  have hrs_u : rankStrict u q v = leftGreaterCount u q := by
    rw [rankStrict_eq_rankBeforeStrict_add, ← huq, ite_eq_right (lt_irrefl _), add_zero]
    rfl
  have hrs_w : rankStrict w q v = leftGreaterCount w q := by
    rw [rankStrict_eq_rankBeforeStrict_add, show v = w q from rfl, ite_eq_right (lt_irrefl _), add_zero]
    rfl
  have hrbs_u : rankBeforeStrict u q v = leftGreaterCount u q := by
    rw [← huq]; rfl
  have hrbs_w : rankBeforeStrict w q v = leftGreaterCount w q := rfl
  have hrc_z := rankCount_eq_rankBefore_add z q v
  have hrs_z := rankStrict_eq_rankBeforeStrict_add z q v
  have hle_zq : v ≤ z q := by
    by_contra hnot
    rw [ite_eq_right hnot] at hrc_z
    omega
  have hnot_lt_zq : ¬ (v < z q) := by
    intro hlt
    rw [ite_eq_left hlt] at hrs_z
    omega
  have hzq : z q = v := le_antisymm (not_lt.mp hnot_lt_zq) hle_zq
  refine ⟨hzq, ?_⟩
  have hrbs_z : rankBeforeStrict z q v = leftGreaterCount w q := by omega
  simpa [leftGreaterCount, rankBeforeStrict, hzq] using hrbs_z

/-- Swapping `(a, b)` across `q` with `z a < z q < z b` increases `leftGreaterCount` at `q` by `1`. -/
lemma leftGreaterCount_swap_of_between {n : ℕ} (z : Equiv.Perm (Fin n)) {a q b : Fin n}
    (haq : a < q) (hqb : q < b) (hza : z a < z q) (hzb : z q < z b) :
    leftGreaterCount (z * Equiv.swap a b) q = leftGreaterCount z q + 1 := by
  have hqa : q ≠ a := ne_of_gt haq
  have hqb' : q ≠ b := ne_of_lt hqb
  have hzq' : (z * Equiv.swap a b) q = z q := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hqa hqb']
  let S₁ := Finset.univ.filter fun i : Fin n => i < q ∧ z q < z i
  let S₂ := Finset.univ.filter fun i : Fin n =>
    i < q ∧ (z * Equiv.swap a b) q < (z * Equiv.swap a b) i
  have ha_not : a ∉ S₁ := by simp [S₁, not_lt.mpr (le_of_lt hza)]
  have hset : S₂ = insert a S₁ := by
    ext i
    simp only [S₂, S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [hzq', Equiv.Perm.mul_apply]
    by_cases hia : i = a
    · rw [hia]; simp [haq, hzb]
    · by_cases hib : i = b
      · rw [hib]; simp [not_lt.mpr (le_of_lt hqb), (ne_of_lt (lt_trans haq hqb)).symm]
      · simp [hia, Equiv.swap_apply_of_ne_of_ne hia hib]
  change S₂.card = S₁.card + 1
  rw [hset, Finset.card_insert_of_notMem ha_not]

end FrozenEntryLemma

section FrozenReduction

/-- Data certifying that `u, w ∈ S_n` restrict on active positions `ePos` and active values `eVal`
to `u', w' ∈ S_m`, while every inactive position `q ∉ range ePos` is frozen in `[u, w]`. -/
structure FrozenData {n m : ℕ} (u w : Equiv.Perm (Fin n)) (u' w' : Equiv.Perm (Fin m)) where
  ePos : Fin m ↪o Fin n
  eVal : Fin m ↪o Fin n
  hu_active : ∀ i : Fin m, u (ePos i) = eVal (u' i)
  hw_active : ∀ i : Fin m, w (ePos i) = eVal (w' i)
  hfrozen_val : ∀ q : Fin n, q ∉ Set.range ePos → u q = w q
  hfrozen_lg : ∀ q : Fin n, q ∉ Set.range ePos → leftGreaterCount u q = leftGreaterCount w q

namespace FrozenData

variable {n m : ℕ} {u w : Equiv.Perm (Fin n)} {u' w' : Equiv.Perm (Fin m)}

lemma hu_inactive_not_mem_range_eVal (D : FrozenData u w u' w') {q : Fin n}
    (hq : q ∉ Set.range D.ePos) : u q ∉ Set.range D.eVal := by
  rintro ⟨k, hk⟩
  apply hq
  refine ⟨u'.symm k, u.injective ?_⟩
  rw [D.hu_active, Equiv.apply_symm_apply, hk]

lemma hu_symm_inactive_not_mem_range_ePos (D : FrozenData u w u' w') {v : Fin n}
    (hv : v ∉ Set.range D.eVal) : u.symm v ∉ Set.range D.ePos := by
  rintro ⟨i, hi⟩
  apply hv
  refine ⟨u' i, ?_⟩
  have := congrArg u hi
  simpa [D.hu_active] using this

/-- Lift a reduced permutation `z' ∈ S_m` to `S_n` by acting via `z'` on active positions/values
and fixing all inactive positions to `u q (= w q)`. -/
noncomputable def liftPerm (D : FrozenData u w u' w') (z' : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin n) where
  toFun x :=
    if h : ∃ i : Fin m, D.ePos i = x then D.eVal (z' h.choose) else u x
  invFun y :=
    if h : ∃ k : Fin m, D.eVal k = y then D.ePos (z'.symm h.choose) else u.symm y
  left_inv x := by
    dsimp only
    by_cases hx : ∃ i : Fin m, D.ePos i = x
    · rw [dite_eq_left hx]
      have hy : ∃ k : Fin m, D.eVal k = D.eVal (z' hx.choose) := ⟨z' hx.choose, rfl⟩
      rw [dite_eq_left hy]
      have hk : hy.choose = z' hx.choose := D.eVal.injective hy.choose_spec
      rw [hk, Equiv.symm_apply_apply, hx.choose_spec]
    · rw [dite_eq_right hx]
      have hy : ¬ ∃ k : Fin m, D.eVal k = u x := D.hu_inactive_not_mem_range_eVal hx
      rw [dite_eq_right hy, Equiv.symm_apply_apply]
  right_inv y := by
    dsimp only
    by_cases hy : ∃ k : Fin m, D.eVal k = y
    · rw [dite_eq_left hy]
      have hx : ∃ i : Fin m, D.ePos i = D.ePos (z'.symm hy.choose) := ⟨z'.symm hy.choose, rfl⟩
      rw [dite_eq_left hx]
      have hi : hx.choose = z'.symm hy.choose := D.ePos.injective hx.choose_spec
      rw [hi, Equiv.apply_symm_apply, hy.choose_spec]
    · rw [dite_eq_right hy]
      have hx : ¬ ∃ i : Fin m, D.ePos i = u.symm y := D.hu_symm_inactive_not_mem_range_ePos hy
      rw [dite_eq_right hx, Equiv.apply_symm_apply]

@[simp] lemma liftPerm_ePos (D : FrozenData u w u' w') (z' : Equiv.Perm (Fin m)) (i : Fin m) :
    D.liftPerm z' (D.ePos i) = D.eVal (z' i) := by
  change (if h : ∃ j : Fin m, D.ePos j = D.ePos i then D.eVal (z' h.choose) else u (D.ePos i)) = _
  have h : ∃ j : Fin m, D.ePos j = D.ePos i := ⟨i, rfl⟩
  rw [dite_eq_left h, D.ePos.injective h.choose_spec]

lemma liftPerm_inactive (D : FrozenData u w u' w') (z' : Equiv.Perm (Fin m)) {q : Fin n}
    (hq : q ∉ Set.range D.ePos) : D.liftPerm z' q = u q := by
  change (if h : ∃ j : Fin m, D.ePos j = q then D.eVal (z' h.choose) else u q) = u q
  have hq' : ¬ ∃ j : Fin m, D.ePos j = q := fun h => hq h
  rw [dite_eq_right hq']

lemma liftPerm_u' (D : FrozenData u w u' w') : D.liftPerm u' = u := by
  apply Equiv.ext; intro x
  by_cases hx : ∃ i : Fin m, D.ePos i = x
  · rcases hx with ⟨i, rfl⟩; simp [D.hu_active]
  · exact D.liftPerm_inactive u' hx

lemma liftPerm_w' (D : FrozenData u w u' w') : D.liftPerm w' = w := by
  apply Equiv.ext; intro x
  by_cases hx : ∃ i : Fin m, D.ePos i = x
  · rcases hx with ⟨i, rfl⟩; simp [D.hw_active]
  · rw [D.liftPerm_inactive w' hx, D.hfrozen_val x hx]

lemma liftPerm_swap (D : FrozenData u w u' w') (z' : Equiv.Perm (Fin m)) (a b : Fin m) :
    D.liftPerm (z' * Equiv.swap a b) = D.liftPerm z' * Equiv.swap (D.ePos a) (D.ePos b) := by
  apply Equiv.ext; intro x
  rw [Equiv.Perm.mul_apply]
  by_cases hx : ∃ i : Fin m, D.ePos i = x
  · rcases hx with ⟨i, rfl⟩
    rw [D.liftPerm_ePos, Equiv.Perm.mul_apply]
    by_cases hia : i = a
    · subst hia; simp
    · by_cases hib : i = b
      · subst hib; simp
      · have h1 : D.ePos i ≠ D.ePos a := fun h => hia (D.ePos.injective h)
        have h2 : D.ePos i ≠ D.ePos b := fun h => hib (D.ePos.injective h)
        rw [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne h1 h2,
          D.liftPerm_ePos]
  · have h1 : x ≠ D.ePos a := fun h => hx ⟨a, h.symm⟩
    have h2 : x ≠ D.ePos b := fun h => hx ⟨b, h.symm⟩
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, D.liftPerm_inactive _ hx, D.liftPerm_inactive _ hx]

lemma mem_range_eVal_of_inactive_eq (D : FrozenData u w u' w') (z : Equiv.Perm (Fin n))
    (hz : ∀ q : Fin n, q ∉ Set.range D.ePos → z q = u q) (i : Fin m) :
    ∃ k : Fin m, D.eVal k = z (D.ePos i) := by
  by_contra hnot
  have hq : u.symm (z (D.ePos i)) ∉ Set.range D.ePos :=
    D.hu_symm_inactive_not_mem_range_ePos hnot
  have heq : z (u.symm (z (D.ePos i))) = z (D.ePos i) := by
    rw [hz _ hq, Equiv.apply_symm_apply]
  exact hq ⟨i, (z.injective heq).symm⟩

lemma mem_range_ePos_of_inactive_eq (D : FrozenData u w u' w') (z : Equiv.Perm (Fin n))
    (hz : ∀ q : Fin n, q ∉ Set.range D.ePos → z q = u q) (k : Fin m) :
    ∃ i : Fin m, D.ePos i = z.symm (D.eVal k) := by
  by_contra hnot
  have heq : z (z.symm (D.eVal k)) = u (z.symm (D.eVal k)) := hz _ hnot
  rw [Equiv.apply_symm_apply] at heq
  exact D.hu_inactive_not_mem_range_eVal hnot ⟨k, heq⟩

/-- Restrict any permutation `z ∈ S_n` agreeing with `u` on all inactive positions back to `S_m`. -/
noncomputable def restrictPerm (D : FrozenData u w u' w') (z : Equiv.Perm (Fin n))
    (hz : ∀ q : Fin n, q ∉ Set.range D.ePos → z q = u q) : Equiv.Perm (Fin m) where
  toFun i := (D.mem_range_eVal_of_inactive_eq z hz i).choose
  invFun k := (D.mem_range_ePos_of_inactive_eq z hz k).choose
  left_inv i := D.ePos.injective (by
    rw [(D.mem_range_ePos_of_inactive_eq z hz _).choose_spec,
      (D.mem_range_eVal_of_inactive_eq z hz i).choose_spec, Equiv.symm_apply_apply])
  right_inv k := D.eVal.injective (by
    rw [(D.mem_range_eVal_of_inactive_eq z hz _).choose_spec,
      (D.mem_range_ePos_of_inactive_eq z hz k).choose_spec, Equiv.apply_symm_apply])

lemma eVal_restrictPerm (D : FrozenData u w u' w') (z : Equiv.Perm (Fin n))
    (hz : ∀ q : Fin n, q ∉ Set.range D.ePos → z q = u q) (i : Fin m) :
    D.eVal (D.restrictPerm z hz i) = z (D.ePos i) :=
  (D.mem_range_eVal_of_inactive_eq z hz i).choose_spec

lemma liftPerm_restrictPerm (D : FrozenData u w u' w') (z : Equiv.Perm (Fin n))
    (hz : ∀ q : Fin n, q ∉ Set.range D.ePos → z q = u q) :
    D.liftPerm (D.restrictPerm z hz) = z := by
  apply Equiv.ext; intro x
  by_cases hx : ∃ i : Fin m, D.ePos i = x
  · rcases hx with ⟨i, rfl⟩
    rw [D.liftPerm_ePos, D.eVal_restrictPerm]
  · rw [D.liftPerm_inactive _ hx, hz x hx]

lemma rankLe_liftPerm_iff (D : FrozenData u w u' w') {z₁' z₂' : Equiv.Perm (Fin m)} :
    RankLe (D.liftPerm z₁') (D.liftPerm z₂') ↔ RankLe z₁' z₂' := by
  -- Helper: split rankCount of liftPerm z' into active and inactive parts.
  have hsplit : ∀ (z' : Equiv.Perm (Fin m)) (r c : Fin n),
      rankCount (D.liftPerm z') r c =
        (Finset.univ.filter fun j : Fin m => D.ePos j ≤ r ∧ c ≤ D.eVal (z' j)).card +
        (Finset.univ.filter fun q : Fin n => q ∉ Set.range D.ePos ∧ q ≤ r ∧ c ≤ u q).card := by
    intro z' r c
    let A := Finset.univ.filter fun i : Fin n => i ∈ Set.range D.ePos ∧ i ≤ r ∧ c ≤ D.liftPerm z' i
    let B := Finset.univ.filter fun i : Fin n => i ∉ Set.range D.ePos ∧ i ≤ r ∧ c ≤ D.liftPerm z' i
    have hunion : (Finset.univ.filter fun i : Fin n => i ≤ r ∧ c ≤ D.liftPerm z' i) = A ∪ B := by
      ext i
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : i ∈ Set.range D.ePos <;> simp [h]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      exact (Finset.mem_filter.mp hiB).2.1 (Finset.mem_filter.mp hiA).2.1
    have hA : A.card = (Finset.univ.filter fun j : Fin m => D.ePos j ≤ r ∧ c ≤ D.eVal (z' j)).card := by
      refine Finset.card_bij (fun i hi => ((Finset.mem_filter.mp hi).2.1).choose) ?_ ?_ ?_
      · intro i hi
        have hmem := (Finset.mem_filter.mp hi).2
        have hspec := hmem.1.choose_spec
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hspec.symm ▸ hmem.2.1, ?_⟩
        have h2 := hmem.2.2
        rw [← hspec, D.liftPerm_ePos] at h2
        exact h2
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := ((Finset.mem_filter.mp hi₁).2.1).choose_spec
        have h2 := ((Finset.mem_filter.mp hi₂).2.1).choose_spec
        rw [← h1, ← h2, heq]
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        have hmemA : D.ePos j ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨j, rfl⟩, hj'.1, by simpa [D.liftPerm_ePos] using hj'.2⟩
        refine ⟨D.ePos j, hmemA, D.ePos.injective ?_⟩
        exact ((Finset.mem_filter.mp hmemA).2.1).choose_spec
    have hB : B = Finset.univ.filter fun q : Fin n => q ∉ Set.range D.ePos ∧ q ≤ r ∧ c ≤ u q := by
      ext q
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hq : q ∈ Set.range D.ePos
      · simp [hq]
      · simp [hq, D.liftPerm_inactive z' hq]
    rw [rankCount, hunion, Finset.card_union_of_disjoint hdisj, hA, hB]
  constructor
  · intro hle r' c'
    have h := hle (D.ePos r') (D.eVal c')
    rw [hsplit z₁', hsplit z₂'] at h
    have hact : ∀ z' : Equiv.Perm (Fin m),
        (Finset.univ.filter fun j : Fin m => D.ePos j ≤ D.ePos r' ∧ D.eVal c' ≤ D.eVal (z' j)).card =
        rankCount z' r' c' := by
      intro z'
      rw [rankCount]; congr 1; ext j
      simp [D.ePos.le_iff_le, D.eVal.le_iff_le]
    rw [hact z₁', hact z₂'] at h
    omega
  · intro hle r c
    rw [hsplit z₁', hsplit z₂']
    suffices (Finset.univ.filter fun j : Fin m => D.ePos j ≤ r ∧ c ≤ D.eVal (z₁' j)).card ≤
        (Finset.univ.filter fun j : Fin m => D.ePos j ≤ r ∧ c ≤ D.eVal (z₂' j)).card by omega
    let R := Finset.univ.filter fun j : Fin m => D.ePos j ≤ r
    let C := Finset.univ.filter fun k : Fin m => c ≤ D.eVal k
    by_cases hR : R.Nonempty
    · by_cases hC : C.Nonempty
      · let r' := R.max' hR
        let c' := C.min' hC
        have hr_iff : ∀ j : Fin m, D.ePos j ≤ r ↔ j ≤ r' := fun j => by
          constructor
          · intro hj; exact Finset.le_max' R j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
          · intro hj
            exact le_trans (D.ePos.monotone hj) (Finset.mem_filter.mp (Finset.max'_mem R hR)).2
        have hc_iff : ∀ k : Fin m, c ≤ D.eVal k ↔ c' ≤ k := fun k => by
          constructor
          · intro hk; exact Finset.min'_le C k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
          · intro hk
            exact le_trans (Finset.mem_filter.mp (Finset.min'_mem C hC)).2 (D.eVal.monotone hk)
        have hact : ∀ z' : Equiv.Perm (Fin m),
            (Finset.univ.filter fun j : Fin m => D.ePos j ≤ r ∧ c ≤ D.eVal (z' j)).card =
            rankCount z' r' c' := by
          intro z'
          rw [rankCount]; congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr_iff, hc_iff]
        rw [hact z₁', hact z₂']
        exact hle r' c'
      · rw [Finset.not_nonempty_iff_eq_empty] at hC
        have hnone : ∀ k : Fin m, ¬ (c ≤ D.eVal k) := fun k hk => by
          have : k ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
          rw [hC] at this; exact Finset.notMem_empty _ this
        simp [hnone]
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      have hnone : ∀ j : Fin m, ¬ (D.ePos j ≤ r) := fun j hj => by
        have : j ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        rw [hR] at this; exact Finset.notMem_empty _ this
      simp [hnone]

lemma bruhatCoverStep_lift (D : FrozenData u w u' w') {z₁' z₂' : Equiv.Perm (Fin m)} {a b : Fin m}
    (hu₁ : RankLe u' z₁') (hw₂ : RankLe z₂' w') (hcov : BruhatCoverStep z₁' z₂' a b) :
    BruhatCoverStep (D.liftPerm z₁') (D.liftPerm z₂') (D.ePos a) (D.ePos b) := by
  have hz₁_u : RankLe u (D.liftPerm z₁') := by
    simpa [D.liftPerm_u'] using D.rankLe_liftPerm_iff.mpr hu₁
  have hz₁_w : RankLe (D.liftPerm z₁') w := by
    simpa [D.liftPerm_w'] using
      D.rankLe_liftPerm_iff.mpr (rankLe_trans (rankLe_of_bruhatCoverStep hcov) hw₂)
  have hz₂_u : RankLe u (D.liftPerm z₂') := by
    simpa [D.liftPerm_u'] using
      D.rankLe_liftPerm_iff.mpr (rankLe_trans hu₁ (rankLe_of_bruhatCoverStep hcov))
  have hz₂_w : RankLe (D.liftPerm z₂') w := by
    simpa [D.liftPerm_w'] using D.rankLe_liftPerm_iff.mpr hw₂
  have hmul : D.liftPerm z₂' = D.liftPerm z₁' * Equiv.swap (D.ePos a) (D.ePos b) := by
    rw [hcov.2.2.2, D.liftPerm_swap]
  refine ⟨D.ePos.lt_iff_lt.mpr hcov.1, ?_, ?_, hmul⟩
  · rw [D.liftPerm_ePos, D.liftPerm_ePos]; exact D.eVal.lt_iff_lt.mpr hcov.2.1
  · intro q haq hqb ⟨h1, h2⟩
    by_cases hq : ∃ c : Fin m, D.ePos c = q
    · rcases hq with ⟨c, rfl⟩
      simp only [D.liftPerm_ePos, D.eVal.lt_iff_lt] at h1 h2
      exact hcov.2.2.1 c (D.ePos.lt_iff_lt.mp haq) (D.ePos.lt_iff_lt.mp hqb) ⟨h1, h2⟩
    · have hfr1 := frozen_entry_of_rankLe hz₁_u hz₁_w (D.hfrozen_val q hq) (D.hfrozen_lg q hq)
      have hfr2 := frozen_entry_of_rankLe hz₂_u hz₂_w (D.hfrozen_val q hq) (D.hfrozen_lg q hq)
      have hinc := leftGreaterCount_swap_of_between (D.liftPerm z₁') haq hqb h1 h2
      rw [← hmul] at hinc
      omega

/-- Lift a saturated chain from `[u', w']` to `[u, w]` along `FrozenData`. -/
noncomputable def chainFromReducedAux (D : FrozenData u w u' w') :
    ∀ {z' : Equiv.Perm (Fin m)}, RankLe u' z' → SaturatedChain z' w' →
      SaturatedChain (D.liftPerm z') w
  | _, _, .nil _ => D.liftPerm_w'.symm ▸ .nil w
  | _, hz', .cons a b h rest =>
    have hrest_u : RankLe u' _ := rankLe_trans hz' (rankLe_of_bruhatCoverStep h)
    have hrest_w : RankLe _ w' := rankLe_of_bruhatLe ⟨rest⟩
    .cons (D.ePos a) (D.ePos b) (D.bruhatCoverStep_lift hz' hrest_w h)
      (D.chainFromReducedAux hrest_u rest)

noncomputable def chainFromReduced (D : FrozenData u w u' w') (C' : SaturatedChain u' w') :
    SaturatedChain u w :=
  D.liftPerm_u' ▸ D.chainFromReducedAux (rankLe_refl u') C'

lemma steps_chainFromReducedAux (D : FrozenData u w u' w') {z' : Equiv.Perm (Fin m)}
    (hz' : RankLe u' z') (C' : SaturatedChain z' w') :
    (D.chainFromReducedAux hz' C').steps = C'.steps.map (fun p => (D.ePos p.1, D.ePos p.2)) := by
  induction C' with
  | nil _ =>
    dsimp [chainFromReducedAux]
    have hcast : ∀ {x y : Equiv.Perm (Fin n)} (h : x = y) (C : SaturatedChain x w),
        (h ▸ C : SaturatedChain y w).steps = C.steps := by
      intro _ _ rfl _; rfl
    rw [hcast]; rfl
  | cons a b h rest ih =>
    simp [chainFromReducedAux, SaturatedChain.steps, ih]

lemma steps_chainFromReduced (D : FrozenData u w u' w') (C' : SaturatedChain u' w') :
    (D.chainFromReduced C').steps = C'.steps.map (fun p => (D.ePos p.1, D.ePos p.2)) := by
  dsimp [chainFromReduced]
  have hcast : ∀ {x y : Equiv.Perm (Fin n)} (h : x = y) (C : SaturatedChain x w),
      (h ▸ C : SaturatedChain y w).steps = C.steps := by
    intro _ _ rfl _; rfl
  rw [hcast, D.steps_chainFromReducedAux]

lemma step_left_mem_range (D : FrozenData u w u' w') {z v : Equiv.Perm (Fin n)} {x y : Fin n}
    (hz : ∀ q : Fin n, q ∉ Set.range D.ePos → z q = u q)
    (hv : ∀ q : Fin n, q ∉ Set.range D.ePos → v q = u q)
    (h : BruhatCoverStep z v x y) : ∃ a : Fin m, D.ePos a = x := by
  by_contra hnot
  have h1 := hv x hnot
  have h2 := hz x hnot
  rw [h.2.2.2, Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h1
  exact (ne_of_lt h.1) (z.injective (h1.trans h2.symm)).symm

lemma step_right_mem_range (D : FrozenData u w u' w') {z v : Equiv.Perm (Fin n)} {x y : Fin n}
    (hz : ∀ q : Fin n, q ∉ Set.range D.ePos → z q = u q)
    (hv : ∀ q : Fin n, q ∉ Set.range D.ePos → v q = u q)
    (h : BruhatCoverStep z v x y) : ∃ b : Fin m, D.ePos b = y := by
  by_contra hnot
  have h1 := hv y hnot
  have h2 := hz y hnot
  rw [h.2.2.2, Equiv.Perm.mul_apply, Equiv.swap_apply_right] at h1
  exact (ne_of_lt h.1) (z.injective (h1.trans h2.symm))

/-- Restrict a saturated chain from `[u, w]` to `[u', w']` along `FrozenData`. -/
noncomputable def chainToReducedAux (D : FrozenData u w u' w') :
    ∀ {z w₀ : Equiv.Perm (Fin n)}, w₀ = w → RankLe u z →
      (hz : ∀ q : Fin n, q ∉ Set.range D.ePos → z q = u q) →
      SaturatedChain z w₀ → SaturatedChain (D.restrictPerm z hz) w'
  | z, _, hw₀, _, hz, .nil _ =>
    have hw_eq : D.restrictPerm z hz = w' := by
      apply Equiv.ext; intro i
      apply D.eVal.injective
      rw [D.eVal_restrictPerm, hw₀, D.hw_active]
    (SaturatedChain.nil w').cast hw_eq.symm rfl
  | z, _, hw₀, huz, hz, @SaturatedChain.cons _ _ v _ x y h rest =>
    have hv_u : RankLe u v := rankLe_trans huz (rankLe_of_bruhatCoverStep h)
    have hv_w : RankLe v w := hw₀ ▸ rankLe_of_bruhatLe ⟨rest⟩
    have hv_fr : ∀ q : Fin n, q ∉ Set.range D.ePos → v q = u q := fun q hq => by
      have := (frozen_entry_of_rankLe hv_u hv_w (D.hfrozen_val q hq) (D.hfrozen_lg q hq)).1
      rw [this, ← D.hfrozen_val q hq]
    let hx_mem := D.step_left_mem_range hz hv_fr h
    let hy_mem := D.step_right_mem_range hz hv_fr h
    let a := hx_mem.choose
    let b := hy_mem.choose
    have ha : D.ePos a = x := hx_mem.choose_spec
    have hb : D.ePos b = y := hy_mem.choose_spec
    have hcov' : BruhatCoverStep (D.restrictPerm z hz) (D.restrictPerm v hv_fr) a b := by
      refine ⟨D.ePos.lt_iff_lt.mp (by rw [ha, hb]; exact h.1), ?_, ?_, ?_⟩
      · apply D.eVal.lt_iff_lt.mp
        rw [D.eVal_restrictPerm, D.eVal_restrictPerm, ha, hb]
        exact h.2.1
      · intro c hac hcb ⟨h1, h2⟩
        apply h.2.2.1 (D.ePos c) (by rw [← ha]; exact D.ePos.lt_iff_lt.mpr hac)
          (by rw [← hb]; exact D.ePos.lt_iff_lt.mpr hcb)
        rw [← D.eVal_restrictPerm z hz c, ← ha, ← hb,
          ← D.eVal_restrictPerm z hz a, ← D.eVal_restrictPerm z hz b]
        exact ⟨D.eVal.lt_iff_lt.mpr h1, D.eVal.lt_iff_lt.mpr h2⟩
      · apply Equiv.ext; intro i
        apply D.eVal.injective
        rw [D.eVal_restrictPerm, Equiv.Perm.mul_apply, D.eVal_restrictPerm, h.2.2.2,
          Equiv.Perm.mul_apply]
        by_cases hia : i = a
        · subst hia; simp [ha, hb]
        · by_cases hib : i = b
          · subst hib; simp [ha, hb]
          · have h1 : D.ePos i ≠ x := fun heq => hia (D.ePos.injective (heq.trans ha.symm))
            have h2 : D.ePos i ≠ y := fun heq => hib (D.ePos.injective (heq.trans hb.symm))
            rw [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne h1 h2]
    .cons a b hcov' (D.chainToReducedAux hw₀ hv_u hv_fr rest)

noncomputable def chainToReduced (D : FrozenData u w u' w') (C : SaturatedChain u w) :
    SaturatedChain u' w' :=
  have hu_eq : D.restrictPerm u (fun _ _ => rfl) = u' := by
    apply Equiv.ext; intro i
    apply D.eVal.injective
    rw [D.eVal_restrictPerm, D.hu_active]
  (D.chainToReducedAux rfl (rankLe_refl u) (fun _ _ => rfl) C).cast hu_eq rfl

lemma steps_chainToReducedAux (D : FrozenData u w u' w') {z w₀ : Equiv.Perm (Fin n)}
    (hw₀ : w₀ = w) (huz : RankLe u z) (hz : ∀ q : Fin n, q ∉ Set.range D.ePos → z q = u q)
    (C : SaturatedChain z w₀) :
    C.steps = (D.chainToReducedAux hw₀ huz hz C).steps.map (fun p => (D.ePos p.1, D.ePos p.2)) := by
  induction C with
  | nil _ =>
    simp [chainToReducedAux, SaturatedChain.steps]
  | @cons u₀ v₀ _ x y h rest ih =>
    dsimp only [chainToReducedAux, SaturatedChain.steps, List.map_cons]
    have hv_fr : ∀ q : Fin n, q ∉ Set.range D.ePos → v₀ q = u q := fun q hq => by
      have := (frozen_entry_of_rankLe (rankLe_trans huz (rankLe_of_bruhatCoverStep h))
        (hw₀ ▸ rankLe_of_bruhatLe ⟨rest⟩) (D.hfrozen_val q hq) (D.hfrozen_lg q hq)).1
      rw [this, ← D.hfrozen_val q hq]
    congr 1
    · exact Prod.ext (D.step_left_mem_range hz hv_fr h).choose_spec.symm
        (D.step_right_mem_range hz hv_fr h).choose_spec.symm
    · exact ih hw₀ _ _

lemma steps_chainToReduced (D : FrozenData u w u' w') (C : SaturatedChain u w) :
    C.steps = (D.chainToReduced C).steps.map (fun p => (D.ePos p.1, D.ePos p.2)) := by
  rw [chainToReduced, SaturatedChain.steps_cast]
  exact D.steps_chainToReducedAux rfl (rankLe_refl u) (fun _ _ => rfl) C

/-- **Frozen-Entry Bruhat Interval Chain Equivalence**: `SaturatedChain u w ≃ SaturatedChain u' w'`. -/
noncomputable def chainEquiv (D : FrozenData u w u' w') :
    SaturatedChain u w ≃ SaturatedChain u' w' where
  toFun := D.chainToReduced
  invFun := D.chainFromReduced
  left_inv C := by
    apply SaturatedChain.steps_injective
    rw [D.steps_chainFromReduced, ← D.steps_chainToReduced]
  right_inv C' := by
    apply SaturatedChain.steps_injective
    have h := D.steps_chainToReduced (D.chainFromReduced C')
    rw [D.steps_chainFromReduced] at h
    have hinj : Function.Injective (fun p : Fin m × Fin m => (D.ePos p.1, D.ePos p.2)) := by
      intro p₁ p₂ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext (D.ePos.injective h1) (D.ePos.injective h2)
    exact (List.map_injective_iff.mpr hinj h).symm

/-- Embed the variable index `j : Fin (m - 1)` into `Fin (n - 1)` as `ePos j`. -/
def embedVar (D : FrozenData u w u' w') : Fin (m - 1) ↪ Fin (n - 1) where
  toFun j := ⟨(D.ePos ⟨j.1, by omega⟩).1, by
    have hlt : D.ePos ⟨j.1, by omega⟩ < D.ePos ⟨j.1 + 1, by omega⟩ :=
      D.ePos.lt_iff_lt.mpr (by simp [Fin.lt_def])
    have h1 : (D.ePos ⟨j.1, by omega⟩).1 < (D.ePos ⟨j.1 + 1, by omega⟩).1 := hlt
    have h2 : (D.ePos ⟨j.1 + 1, by omega⟩).1 < n := (D.ePos ⟨j.1 + 1, by omega⟩).2
    omega⟩
  inj' j₁ j₂ heq := by
    have h1 : (D.ePos ⟨j₁.1, by omega⟩).1 = (D.ePos ⟨j₂.1, by omega⟩).1 :=
      congrArg (Fin.val (n := n - 1)) heq
    have h2 : D.ePos ⟨j₁.1, by omega⟩ = D.ePos ⟨j₂.1, by omega⟩ := Fin.ext h1
    exact Fin.ext (congrArg (Fin.val (n := m)) (D.ePos.injective h2))

/-- Algebra homomorphism projecting `ℚ[x_0, ..., x_{n-2}]` to `ℚ[y_0, ..., y_{m-2}]` by
`X (embedVar j) ↦ X j` and `X c ↦ 0` for `c ∉ range embedVar`. -/
noncomputable def varProj (D : FrozenData u w u' w') :
    MvPolynomial (Fin (n - 1)) ℚ →ₐ[ℚ] MvPolynomial (Fin (m - 1)) ℚ :=
  MvPolynomial.aeval fun c : Fin (n - 1) =>
    if h : ∃ j : Fin (m - 1), D.embedVar j = c then MvPolynomial.X h.choose else 0

lemma varProj_X_embedVar (D : FrozenData u w u' w') (j : Fin (m - 1)) :
    D.varProj (MvPolynomial.X (D.embedVar j)) = MvPolynomial.X j := by
  rw [varProj, MvPolynomial.aeval_X]
  have h : ∃ j' : Fin (m - 1), D.embedVar j' = D.embedVar j := ⟨j, rfl⟩
  rw [dite_eq_left h, D.embedVar.injective h.choose_spec]

lemma varProj_X_of_not_mem (D : FrozenData u w u' w') {c : Fin (n - 1)}
    (hc : c ∉ Set.range D.embedVar) :
    D.varProj (MvPolynomial.X c) = 0 := by
  rw [varProj, MvPolynomial.aeval_X]
  have hc' : ¬ ∃ j : Fin (m - 1), D.embedVar j = c := fun h => hc h
  rw [dite_eq_right hc']

lemma varProj_stepLabel (D : FrozenData u w u' w') (a b : Fin m) :
    D.varProj (stepLabel (D.ePos a) (D.ePos b)) = stepLabel a b := by
  rw [stepLabel, map_sum, stepLabel]
  let S := Finset.univ.filter fun c : Fin (n - 1) => (D.ePos a).1 ≤ c.1 ∧ c.1 < (D.ePos b).1
  let T := Finset.univ.filter fun j : Fin (m - 1) => a.1 ≤ j.1 ∧ j.1 < b.1
  change ∑ c ∈ S, D.varProj (MvPolynomial.X c) = ∑ j ∈ T, MvPolynomial.X j
  have hsub : T.image D.embedVar ⊆ S := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
    have hj' := (Finset.mem_filter.mp hj).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, embedVar]
    have h1 : D.ePos a ≤ D.ePos ⟨j.1, by omega⟩ := D.ePos.le_iff_le.mpr (by simpa [Fin.le_def] using hj'.1)
    have h2 : D.ePos ⟨j.1, by omega⟩ < D.ePos b := D.ePos.lt_iff_lt.mpr (by simpa [Fin.lt_def] using hj'.2)
    exact ⟨h1, h2⟩
  have hzero : ∀ c ∈ S, c ∉ T.image D.embedVar → D.varProj (MvPolynomial.X c) = 0 := by
    intro c hc hnot
    apply D.varProj_X_of_not_mem
    rintro ⟨j, rfl⟩
    apply hnot
    refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
    have hc' := (Finset.mem_filter.mp hc).2
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : a ≤ ⟨j.1, by omega⟩ := D.ePos.le_iff_le.mp hc'.1
    have h2 : (⟨j.1, by omega⟩ : Fin m) < b := D.ePos.lt_iff_lt.mp hc'.2
    exact ⟨h1, h2⟩
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun j₁ _ j₂ _ h => D.embedVar.injective h)]
  refine Finset.sum_congr rfl fun j _ => D.varProj_X_embedVar j

lemma varProj_chainWeight (D : FrozenData u w u' w') (C : SaturatedChain u w) :
    D.varProj (chainWeight C) = chainWeight (D.chainToReduced C) := by
  rw [chainWeight_eq_list_prod, chainWeight_eq_list_prod, map_list_prod,
    D.steps_chainToReduced C, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  exact D.varProj_stepLabel p.1 p.2

lemma varProj_postnikovStanleyPoly (D : FrozenData u w u' w') :
    D.varProj (postnikovStanleyPoly u w) = postnikovStanleyPoly u' w' := by
  by_cases hle : BruhatLe u w
  · obtain ⟨C₀⟩ := hle
    have hlen : invCount w - invCount u = invCount w' - invCount u' := by
      rw [← C₀.length_eq_invCount_sub, ← (D.chainToReduced C₀).length_eq_invCount_sub,
        ← C₀.length_steps, ← (D.chainToReduced C₀).length_steps,
        D.steps_chainToReduced C₀, List.length_map]
    rw [postnikovStanleyPoly, postnikovStanleyPoly, hlen, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv D.chainEquiv
      (fun C => D.varProj (chainWeight C)) (fun C' => chainWeight C') fun C => ?_
    exact D.varProj_chainWeight C
  · have hle' : ¬ BruhatLe u' w' := fun ⟨C'⟩ => hle ⟨D.chainFromReduced C'⟩
    have : IsEmpty (SaturatedChain u w) := ⟨fun C => hle ⟨C⟩⟩
    have : IsEmpty (SaturatedChain u' w') := ⟨fun C' => hle' ⟨C'⟩⟩
    simp [postnikovStanleyPoly]

lemma varProj_comp_rename (D : FrozenData u w u' w') :
    D.varProj.comp (MvPolynomial.rename (R := ℚ) D.embedVar) = AlgHom.id ℚ _ := by
  apply MvPolynomial.algHom_ext
  intro j
  simp [D.varProj_X_embedVar]

lemma coeff_varProj (D : FrozenData u w u' w') (f : MvPolynomial (Fin (n - 1)) ℚ)
    (d' : Fin (m - 1) →₀ ℕ) :
    (D.varProj f).coeff d' = f.coeff (Finsupp.mapDomain D.embedVar d') := by
  induction f using MvPolynomial.induction_on' with
  | monomial d r =>
    by_cases hsupp : ∀ c : Fin (n - 1), d c ≠ 0 → c ∈ Set.range D.embedVar
    · let d₀ : Fin (m - 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => d (D.embedVar j)
      have hd_eq : Finsupp.mapDomain D.embedVar d₀ = d := by
        ext c
        by_cases hc : ∃ j : Fin (m - 1), D.embedVar j = c
        · rcases hc with ⟨j, rfl⟩
          rw [Finsupp.mapDomain_apply_of_injective D.embedVar.injective]
          rfl
        · rw [Finsupp.mapDomain_of_notMem_range _ _ hc]
          by_contra hne
          exact hc (hsupp c (Ne.symm hne))
      have hproj : D.varProj (MvPolynomial.monomial d r) = MvPolynomial.monomial d₀ r := by
        rw [← hd_eq, ← MvPolynomial.rename_monomial]
        exact AlgHom.congr_fun D.varProj_comp_rename (MvPolynomial.monomial d₀ r)
      rw [hproj, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, ← hd_eq]
      have hiff : d₀ = d' ↔ Finsupp.mapDomain D.embedVar d₀ = Finsupp.mapDomain D.embedVar d' :=
        (Finsupp.mapDomain_injective D.embedVar.injective).eq_iff.symm
      by_cases heq : d₀ = d'
      · rw [ite_eq_left heq, ite_eq_left (hiff.mp heq)]
      · rw [ite_eq_right heq, ite_eq_right (fun h => heq (hiff.mpr h))]
    · push Not at hsupp
      obtain ⟨c₀, hne₀, hnot_mem⟩ := hsupp
      have hnot_mem' : ¬ ∃ j : Fin (m - 1), D.embedVar j = c₀ := fun h => hnot_mem h
      have hproj : D.varProj (MvPolynomial.monomial d r) = 0 := by
        rw [varProj, MvPolynomial.aeval_monomial]
        have hprod : (d.prod fun c k =>
            (if h : ∃ j : Fin (m - 1), D.embedVar j = c then MvPolynomial.X h.choose else (0 : MvPolynomial (Fin (m - 1)) ℚ)) ^ k) = 0 := by
          rw [Finsupp.prod]
          refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hne₀) ?_
          rw [dite_eq_right hnot_mem', zero_pow hne₀]
        rw [hprod, mul_zero]
      have hne_map : d ≠ Finsupp.mapDomain D.embedVar d' := by
        intro heq
        have hc0 := congrArg (fun g : Fin (n - 1) →₀ ℕ => g c₀) heq
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnot_mem] at hc0
        exact hne₀ hc0
      simp [hproj, MvPolynomial.coeff_monomial, hne_map]
  | add p q ihp ihq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihp, ihq]

/-- Linear embedding of `ℝ^(m-1)` into `ℝ^(n-1)` supported on `range embedVar`. -/
noncomputable def padReal (D : FrozenData u w u' w') :
    (Fin (m - 1) → ℝ) →ₗ[ℝ] (Fin (n - 1) → ℝ) where
  toFun y c := if h : ∃ j : Fin (m - 1), D.embedVar j = c then y h.choose else 0
  map_add' y₁ y₂ := by
    ext c; by_cases h : ∃ j : Fin (m - 1), D.embedVar j = c <;> simp [h]
  map_smul' a y := by
    ext c; by_cases h : ∃ j : Fin (m - 1), D.embedVar j = c <;> simp [h]

lemma padReal_injective (D : FrozenData u w u' w') : Function.Injective D.padReal := by
  intro y₁ y₂ heq
  ext j
  have h := congrFun heq (D.embedVar j)
  have hex : ∃ j' : Fin (m - 1), D.embedVar j' = D.embedVar j := ⟨j, rfl⟩
  simp only [padReal, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hex,
    D.embedVar.injective hex.choose_spec] at h
  exact h

lemma padReal_exponentToReal (D : FrozenData u w u' w') (d' : Fin (m - 1) →₀ ℕ) :
    D.padReal (exponentToReal d') = exponentToReal (Finsupp.mapDomain D.embedVar d') := by
  ext c
  simp only [padReal, LinearMap.coe_mk, AddHom.coe_mk, exponentToReal]
  by_cases h : ∃ j : Fin (m - 1), D.embedVar j = c
  · rcases h with ⟨j, rfl⟩
    have hex : ∃ j' : Fin (m - 1), D.embedVar j' = D.embedVar j := ⟨j, rfl⟩
    rw [dite_eq_left hex, D.embedVar.injective hex.choose_spec,
      Finsupp.mapDomain_apply_of_injective D.embedVar.injective]
  · rw [dite_eq_right h, Finsupp.mapDomain_of_notMem_range _ _ h, Nat.cast_zero]

/-- Supporting-face projection of Newton polytopes under `varProj`. -/
lemma image_newtonPolytope_varProj (D : FrozenData u w u' w')
    (f : MvPolynomial (Fin (n - 1)) ℚ) :
    D.padReal '' newtonPolytope (D.varProj f) =
      newtonPolytope f ∩ {x : Fin (n - 1) → ℝ | ∀ c : Fin (n - 1), c ∉ Set.range D.embedVar → x c = 0} := by
  let F : Set (Fin (n - 1) → ℝ) := {x | ∀ c : Fin (n - 1), c ∉ Set.range D.embedVar → x c = 0}
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hmem : D.padReal y ∈ convexHull ℝ (D.padReal '' (exponentToReal '' ((D.varProj f).support : Set _))) := by
      rw [← LinearMap.image_convexHull]
      exact ⟨y, hy, rfl⟩
    have hsub : D.padReal '' (exponentToReal '' ((D.varProj f).support : Set _)) ⊆
        (exponentToReal '' (f.support : Set _)) ∩ F := by
      rintro _ ⟨_, ⟨d', hd', rfl⟩, rfl⟩
      rw [D.padReal_exponentToReal]
      refine ⟨⟨Finsupp.mapDomain D.embedVar d', ?_, rfl⟩, ?_⟩
      · rw [Finset.mem_coe, MvPolynomial.mem_support_iff] at hd' ⊢
        rwa [← D.coeff_varProj f d']
      · intro c hc
        simp [exponentToReal, Finsupp.mapDomain_of_notMem_range _ _ hc]
    have hFconv : Convex ℝ F := by
      intro x₁ hx₁ x₂ hx₂ a b _ _ _ c hc
      simp [Pi.add_apply, Pi.smul_apply, hx₁ c hc, hx₂ c hc]
    have hconv : Convex ℝ (newtonPolytope f ∩ F) := (convex_convexHull ℝ _).inter hFconv
    have hsub' : D.padReal '' (exponentToReal '' ((D.varProj f).support : Set _)) ⊆ newtonPolytope f ∩ F :=
      fun z hz => ⟨subset_convexHull ℝ _ (hsub hz).1, (hsub hz).2⟩
    exact convexHull_min hsub' hconv hmem
  · rintro ⟨hx_np, hxF⟩
    let K : Set (Fin (n - 1) → ℝ) :=
      {z | (∀ c : Fin (n - 1), 0 ≤ z c) ∧ (z ∈ F → z ∈ D.padReal '' newtonPolytope (D.varProj f))}
    have hKconv : Convex ℝ K := by
      intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      refine ⟨fun c => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hx₁.1 c)) (mul_nonneg hb (hx₂.1 c)), ?_⟩
      intro hzF
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        subst ha0; rw [hb1, zero_smul, one_smul, zero_add] at hzF ⊢
        exact hx₂.2 hzF
      · by_cases hb0 : b = 0
        · have ha1 : a = 1 := by linarith
          subst hb0; rw [ha1, one_smul, zero_smul, add_zero] at hzF ⊢
          exact hx₁.2 hzF
        · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          have hx₁F : x₁ ∈ F := fun c hc => by
            have h0 := hzF c hc
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
            nlinarith [hx₁.1 c, hx₂.1 c]
          have hx₂F : x₂ ∈ F := fun c hc => by
            have h0 := hzF c hc
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
            nlinarith [hx₁.1 c, hx₂.1 c]
          exact ((convex_convexHull ℝ _).linear_image D.padReal) (hx₁.2 hx₁F) (hx₂.2 hx₂F) ha hb hab
    have hsub : exponentToReal '' (f.support : Set _) ⊆ K := by
      rintro _ ⟨d, hd, rfl⟩
      refine ⟨fun c => Nat.cast_nonneg (d c), ?_⟩
      intro hdF
      let d₀ : Fin (m - 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => d (D.embedVar j)
      have hd_eq : Finsupp.mapDomain D.embedVar d₀ = d := by
        ext c
        by_cases hc : ∃ j : Fin (m - 1), D.embedVar j = c
        · rcases hc with ⟨j, rfl⟩
          rw [Finsupp.mapDomain_apply_of_injective D.embedVar.injective]; rfl
        · rw [Finsupp.mapDomain_of_notMem_range _ _ hc]
          have h0 : (d c : ℝ) = 0 := hdF c hc
          exact (Nat.cast_eq_zero.mp h0).symm
      have hd₀_supp : d₀ ∈ (D.varProj f).support := by
        rw [MvPolynomial.mem_support_iff, D.coeff_varProj, hd_eq]
        exact MvPolynomial.mem_support_iff.mp (Finset.mem_coe.mp hd)
      refine ⟨exponentToReal d₀, subset_convexHull ℝ _ ⟨d₀, Finset.mem_coe.mpr hd₀_supp, rfl⟩, ?_⟩
      rw [D.padReal_exponentToReal, hd_eq]
    exact (convexHull_min hsub hKconv hx_np).2 hxF

/-- **General Frozen-Entry SCNP Inheritance**: if `[u, w]` reduces via `FrozenData` to `[u', w']`,
then `HasSCNP u w → HasSCNP u' w'`. -/
theorem hasSCNP_reduced (D : FrozenData u w u' w') (h : HasSCNP u w) : HasSCNP u' w' := by
  rcases h with ⟨C, hnewton⟩
  refine ⟨D.chainToReduced C, ?_⟩
  have h1 := D.image_newtonPolytope_varProj (chainWeight C)
  have h2 := D.image_newtonPolytope_varProj (postnikovStanleyPoly u w)
  rw [D.varProj_chainWeight C] at h1
  rw [D.varProj_postnikovStanleyPoly] at h2
  rw [hnewton] at h1
  have himg : D.padReal '' newtonPolytope (chainWeight (D.chainToReduced C)) =
      D.padReal '' newtonPolytope (postnikovStanleyPoly u' w') := h1.trans h2.symm
  exact Set.image_injective.mpr D.padReal_injective himg

/-- Contrapositive form: non-SCNP is inherited from `[u', w']` to `[u, w]` across any frozen
embedding. -/
theorem not_hasSCNP (D : FrozenData u w u' w') (h : ¬ HasSCNP u' w') : ¬ HasSCNP u w :=
  fun h' => h (D.hasSCNP_reduced h')

/-- **General Frozen-Entry Support-SCNP Inheritance**: if `[u, w]` reduces via `FrozenData` to
`[u', w']`, then `HasSupportSCNP u w → HasSupportSCNP u' w'` directly under the monomial-support
equality definition (An–Tung–Zhang Def. 3.1; Shah Def. 1.3). -/
theorem hasSupportSCNP_reduced (D : FrozenData u w u' w') (h : HasSupportSCNP u w) :
    HasSupportSCNP u' w' := by
  rcases h with ⟨C, hsupp⟩
  refine ⟨D.chainToReduced C, ?_⟩
  ext d'
  rw [← D.varProj_chainWeight C, ← D.varProj_postnikovStanleyPoly,
    MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff,
    D.coeff_varProj, D.coeff_varProj,
    ← MvPolynomial.mem_support_iff, ← MvPolynomial.mem_support_iff, hsupp]

/-- Contrapositive form for `HasSupportSCNP`. -/
theorem not_hasSupportSCNP (D : FrozenData u w u' w') (h : ¬ HasSupportSCNP u' w') :
    ¬ HasSupportSCNP u w :=
  fun h' => h (D.hasSupportSCNP_reduced h')

end FrozenData

end FrozenReduction

section SingleEntryInsertion

/-- Predecessor index in `Fin k` for `x : Fin (k + 1)` with `x ≠ q`. -/
def predOfNe {k : ℕ} (q x : Fin (k + 1)) (h : x ≠ q) : Fin k :=
  if hlt : x.1 < q.1 then ⟨x.1, by have := q.2; omega⟩
  else ⟨x.1 - 1, by
    have hx : x.1 ≠ q.1 := fun heq => h (Fin.ext heq)
    have := x.2
    omega⟩

lemma succAbove_predOfNe {k : ℕ} (q x : Fin (k + 1)) (h : x ≠ q) :
    q.succAbove (predOfNe q x h) = x := by
  apply Fin.ext
  unfold predOfNe
  by_cases hlt : x.1 < q.1
  · rw [dite_eq_left hlt]
    have hlt' : (⟨x.1, by have := q.2; omega⟩ : Fin k).castSucc < q := hlt
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
    rfl
  · rw [dite_eq_right hlt]
    have hx : x.1 ≠ q.1 := fun heq => h (Fin.ext heq)
    have hge : q ≤ (⟨x.1 - 1, by have := x.2; omega⟩ : Fin k).castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc]; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hge]
    simp only [Fin.val_succ]; omega

lemma predOfNe_succAbove {k : ℕ} (q : Fin (k + 1)) (i : Fin k) :
    predOfNe q (q.succAbove i) (q.succAbove_ne i) = i :=
  Fin.succAbove_right_injective (succAbove_predOfNe q (q.succAbove i) (q.succAbove_ne i))

/-- Insert value `v` at position `q` into a permutation `σ ∈ S_k`, producing a permutation in
`S_{k+1}` sending `q ↦ v` and `q.succAbove i ↦ v.succAbove (σ i)`. -/
def insertPerm {k : ℕ} (q v : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun x := if h : x = q then v else v.succAbove (σ (predOfNe q x h))
  invFun y := if h : y = v then q else q.succAbove (σ.symm (predOfNe v y h))
  left_inv x := by
    have hsp : ∀ (a z : Fin (k + 1)) (hz : z ≠ a), a.succAbove (predOfNe a z hz) = z := by
      intro a z hz
      apply Fin.ext
      unfold predOfNe
      by_cases hlt : z.1 < a.1
      · rw [dite_eq_left hlt]
        have hlt' : (⟨z.1, by have := a.2; omega⟩ : Fin k).castSucc < a := hlt
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
        rfl
      · rw [dite_eq_right hlt]
        have hne : z.1 ≠ a.1 := fun heq => hz (Fin.ext heq)
        have hge : a ≤ (⟨z.1 - 1, by have := z.2; omega⟩ : Fin k).castSucc := by
          simp only [Fin.le_def, Fin.val_castSucc]; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hge]
        simp only [Fin.val_succ]; omega
    have hps : ∀ (a : Fin (k + 1)) (i : Fin k), predOfNe a (a.succAbove i) (a.succAbove_ne i) = i :=
      fun a i => Fin.succAbove_right_injective (hsp a (a.succAbove i) (a.succAbove_ne i))
    dsimp only
    by_cases h : x = q
    · subst h; simp
    · rw [dite_eq_right h, dite_eq_right (v.succAbove_ne _), hps, Equiv.symm_apply_apply, hsp]
  right_inv y := by
    have hsp : ∀ (a z : Fin (k + 1)) (hz : z ≠ a), a.succAbove (predOfNe a z hz) = z := by
      intro a z hz
      apply Fin.ext
      unfold predOfNe
      by_cases hlt : z.1 < a.1
      · rw [dite_eq_left hlt]
        have hlt' : (⟨z.1, by have := a.2; omega⟩ : Fin k).castSucc < a := hlt
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
        rfl
      · rw [dite_eq_right hlt]
        have hne : z.1 ≠ a.1 := fun heq => hz (Fin.ext heq)
        have hge : a ≤ (⟨z.1 - 1, by have := z.2; omega⟩ : Fin k).castSucc := by
          simp only [Fin.le_def, Fin.val_castSucc]; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hge]
        simp only [Fin.val_succ]; omega
    have hps : ∀ (a : Fin (k + 1)) (i : Fin k), predOfNe a (a.succAbove i) (a.succAbove_ne i) = i :=
      fun a i => Fin.succAbove_right_injective (hsp a (a.succAbove i) (a.succAbove_ne i))
    dsimp only
    by_cases h : y = v
    · subst h; simp
    · rw [dite_eq_right h, dite_eq_right (q.succAbove_ne _), hps, Equiv.apply_symm_apply, hsp]

@[simp] lemma insertPerm_at {k : ℕ} (q v : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) :
    insertPerm q v σ q = v := by
  simp [insertPerm]

@[simp] lemma insertPerm_succAbove {k : ℕ} (q v : Fin (k + 1)) (σ : Equiv.Perm (Fin k))
    (i : Fin k) :
    insertPerm q v σ (q.succAbove i) = v.succAbove (σ i) := by
  simp [insertPerm, q.succAbove_ne i, predOfNe_succAbove]

/-- Build `FrozenData` for a single-entry insertion `insertPerm q v` whenever the inserted entry
has equal `leftGreaterCount` in `insertPerm q v σ` and `insertPerm q v π`. -/
def insertPermFrozenData {k : ℕ} (q v : Fin (k + 1)) {σ π : Equiv.Perm (Fin k)}
    (hlg : leftGreaterCount (insertPerm q v σ) q = leftGreaterCount (insertPerm q v π) q) :
    FrozenData (insertPerm q v σ) (insertPerm q v π) σ π where
  ePos := Fin.succAboveOrderEmb q
  eVal := Fin.succAboveOrderEmb v
  hu_active i := by simp
  hw_active i := by simp
  hfrozen_val x hx := by
    have hxq : x = q := by
      by_contra hne
      exact hx ⟨predOfNe q x hne, by simp [succAbove_predOfNe]⟩
    subst hxq; simp
  hfrozen_lg x hx := by
    have hxq : x = q := by
      by_contra hne
      exact hx ⟨predOfNe q x hne, by simp [succAbove_predOfNe]⟩
    subst hxq; exact hlg

/-- **Frozen Single-Entry Insertion SCNP Inheritance** (a partial result toward Shah,
`arXiv:2611.37903v1`, Open Problem 1):
if `σ ≤ π` fails `HasSCNP` and inserting value `v` at position `q` preserves `leftGreaterCount` at
`q`, then `insertPerm q v σ ≤ insertPerm q v π` in strong Bruhat order and also fails `HasSCNP`. -/
theorem bruhatLe_and_not_hasSCNP_of_frozen_insert {k : ℕ} (q v : Fin (k + 1))
    {σ π : Equiv.Perm (Fin k)} (hle : BruhatLe σ π)
    (hlg : leftGreaterCount (insertPerm q v σ) q = leftGreaterCount (insertPerm q v π) q)
    (hnot : ¬ HasSCNP σ π) :
    BruhatLe (insertPerm q v σ) (insertPerm q v π) ∧
      ¬ HasSCNP (insertPerm q v σ) (insertPerm q v π) := by
  let D := insertPermFrozenData q v hlg
  refine ⟨⟨D.chainFromReduced hle.some⟩, D.not_hasSCNP hnot⟩

/-- Same frozen single-entry insertion inheritance directly under the monomial-support equality
formulation `HasSupportSCNP` (An–Tung–Zhang Def. 3.1; Shah Def. 1.3). -/
theorem bruhatLe_and_not_hasSupportSCNP_of_frozen_insert {k : ℕ} (q v : Fin (k + 1))
    {σ π : Equiv.Perm (Fin k)} (hle : BruhatLe σ π)
    (hlg : leftGreaterCount (insertPerm q v σ) q = leftGreaterCount (insertPerm q v π) q)
    (hnot : ¬ HasSupportSCNP σ π) :
    BruhatLe (insertPerm q v σ) (insertPerm q v π) ∧
      ¬ HasSupportSCNP (insertPerm q v σ) (insertPerm q v π) := by
  let D := insertPermFrozenData q v hlg
  refine ⟨⟨D.chainFromReduced hle.some⟩, D.not_hasSupportSCNP hnot⟩

lemma leftGreaterCount_insertPerm_pos_zero {k : ℕ} (v : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) :
    leftGreaterCount (insertPerm 0 v σ) 0 = 0 := by
  have h0 : ∀ i : Fin (k + 1), ¬ (i < 0) := fun i hi => by
    have : i.1 < 0 := hi; omega
  simp [leftGreaterCount, h0]

lemma leftGreaterCount_insertPerm_val_last {k : ℕ} (q : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) :
    leftGreaterCount (insertPerm q (Fin.last k) σ) q = 0 := by
  have h0 : ∀ i : Fin (k + 1), ¬ (Fin.last k < insertPerm q (Fin.last k) σ i) := fun i hi => by
    have h1 : k < (insertPerm q (Fin.last k) σ i).1 := hi
    have h2 := (insertPerm q (Fin.last k) σ i).2
    omega
  simp [leftGreaterCount, h0]

lemma leftGreaterCount_insertPerm_val_zero {k : ℕ} (q : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) :
    leftGreaterCount (insertPerm q 0 σ) q = (Finset.univ.filter fun i : Fin (k + 1) => i < q).card := by
  rw [leftGreaterCount, insertPerm_at]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro hiq
  have hne : insertPerm q 0 σ i ≠ 0 := by
    intro heq
    have := (insertPerm q 0 σ).injective (heq.trans (insertPerm_at q 0 σ).symm)
    exact ne_of_lt hiq this
  exact Fin.pos_of_ne_zero hne

lemma leftGreaterCount_insertPerm_pos_last {k : ℕ} (v : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) :
    leftGreaterCount (insertPerm (Fin.last k) v σ) (Fin.last k) =
      (Finset.univ.filter fun y : Fin (k + 1) => v < y).card := by
  rw [leftGreaterCount, insertPerm_at]
  refine Finset.card_bij (fun i _ => insertPerm (Fin.last k) v σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2
  · intro i₁ _ i₂ _ h
    exact (insertPerm (Fin.last k) v σ).injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨(insertPerm (Fin.last k) v σ).symm y, ?_, Equiv.apply_symm_apply _ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
    refine ⟨?_, hy⟩
    have hne : (insertPerm (Fin.last k) v σ).symm y ≠ Fin.last k := by
      intro heq
      have hy' : y = v := by
        have := congrArg (insertPerm (Fin.last k) v σ) heq
        simpa using this
      exact ne_of_gt hy hy'
    exact lt_of_le_of_ne (Fin.le_last _) hne

/-- Boundary insertion inheritance: prepending any value `v` preserves non-SCNP. -/
theorem not_hasSCNP_of_insert_pos_zero {k : ℕ} (v : Fin (k + 1)) {σ π : Equiv.Perm (Fin k)}
    (hle : BruhatLe σ π) (hnot : ¬ HasSCNP σ π) :
    BruhatLe (insertPerm 0 v σ) (insertPerm 0 v π) ∧
      ¬ HasSCNP (insertPerm 0 v σ) (insertPerm 0 v π) :=
  bruhatLe_and_not_hasSCNP_of_frozen_insert 0 v hle
    (by rw [leftGreaterCount_insertPerm_pos_zero, leftGreaterCount_insertPerm_pos_zero]) hnot

/-- Boundary insertion inheritance: appending any value `v` preserves non-SCNP. -/
theorem not_hasSCNP_of_insert_pos_last {k : ℕ} (v : Fin (k + 1)) {σ π : Equiv.Perm (Fin k)}
    (hle : BruhatLe σ π) (hnot : ¬ HasSCNP σ π) :
    BruhatLe (insertPerm (Fin.last k) v σ) (insertPerm (Fin.last k) v π) ∧
      ¬ HasSCNP (insertPerm (Fin.last k) v σ) (insertPerm (Fin.last k) v π) :=
  bruhatLe_and_not_hasSCNP_of_frozen_insert (Fin.last k) v hle
    (by rw [leftGreaterCount_insertPerm_pos_last, leftGreaterCount_insertPerm_pos_last]) hnot

/-- Boundary insertion inheritance: inserting the minimum value `0` anywhere preserves non-SCNP. -/
theorem not_hasSCNP_of_insert_val_zero {k : ℕ} (q : Fin (k + 1)) {σ π : Equiv.Perm (Fin k)}
    (hle : BruhatLe σ π) (hnot : ¬ HasSCNP σ π) :
    BruhatLe (insertPerm q 0 σ) (insertPerm q 0 π) ∧
      ¬ HasSCNP (insertPerm q 0 σ) (insertPerm q 0 π) :=
  bruhatLe_and_not_hasSCNP_of_frozen_insert q 0 hle
    (by rw [leftGreaterCount_insertPerm_val_zero, leftGreaterCount_insertPerm_val_zero]) hnot

/-- Boundary insertion inheritance: inserting the maximum value `last` anywhere preserves non-SCNP. -/
theorem not_hasSCNP_of_insert_val_last {k : ℕ} (q : Fin (k + 1)) {σ π : Equiv.Perm (Fin k)}
    (hle : BruhatLe σ π) (hnot : ¬ HasSCNP σ π) :
    BruhatLe (insertPerm q (Fin.last k) σ) (insertPerm q (Fin.last k) π) ∧
      ¬ HasSCNP (insertPerm q (Fin.last k) σ) (insertPerm q (Fin.last k) π) :=
  bruhatLe_and_not_hasSCNP_of_frozen_insert q (Fin.last k) hle
    (by rw [leftGreaterCount_insertPerm_val_last, leftGreaterCount_insertPerm_val_last]) hnot

end SingleEntryInsertion

end PostnikovStanley


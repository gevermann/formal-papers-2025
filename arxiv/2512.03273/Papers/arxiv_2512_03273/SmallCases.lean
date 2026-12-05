module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imre Bárány and Jeck Lim, "Balancing games on unbounded sets", arXiv:2512.03273 (2025-12-02),
https://arxiv.org/abs/2512.03273. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_03273.Defs

import Mathlib.Order.PiLex

/-!
# Small-Dimension Middle-Layer Signings (`arXiv:2512.03273`, Appendix)

This module formalizes the Appendix of Imre Bárány and Jeck Lim, *"Balancing games on unbounded
sets"* (`arXiv:2512.03273`), resolving the middle-layer signing problem for small even dimensions:

- **Middle-layer sets (`V₀^{±}` and `V₀`)**: `middleLayerPmInt`, `middleLayerInt`, and
  `middleLayerVectors`, together with membership characterizations and `V₀^{±} = V₀ ⊔ (-V₀)`.
- **Algebraic cyclic-shift `ρ`-orbit reduction**: for every `n > 0`, every `ρ`-orbit in `V₀^{±}`
  sums to `0`, non-self-negating orbits cancel pairwise via a canonical lexicographic representative
  order without finite enumeration over `2^n`, and self-negating vectors (`-v ∈ orbit(v)`) are
  characterized by `∃ g, 2 * g ∣ n ∧ ρ^[g] v = -v` and parameterized by `Fin g → Bool`.
- **Small cases `n ∈ {6, 10, 12}` and `n ∈ {2, 4, 8}`**: SAT-table sign assignments verified by
  `decide` on domains of size
  at most `64`, plus the cyclic-shift corollary producing the `\label{lem:nevencenter}` /
  `\label{lem:npow2}` offset vector `w_i = 1` if `(i + 1) % 4 ≠ 0` else `-3` for `n ∈ {4, 8}`.

## Main declarations

- `Papers.arxiv_2512_03273.middleLayerPmInt`, `Papers.arxiv_2512_03273.middleLayerInt`,
  `Papers.arxiv_2512_03273.middleLayerVectors`.
- `Papers.arxiv_2512_03273.cyclicShift`, `Papers.arxiv_2512_03273.cyclicOrbit`,
  `Papers.arxiv_2512_03273.sum_cyclicOrbit_eq_zero`,
  `Papers.arxiv_2512_03273.sum_nonSelfNeg_middleLayerPmInt_eq_zero`,
  `Papers.arxiv_2512_03273.neg_mem_cyclicOrbit_iff`,
  `Papers.arxiv_2512_03273.expandHalfPeriod`,
  `Papers.arxiv_2512_03273.filter_cyclicShift_iterate_eq_neg`.
- `Papers.arxiv_2512_03273.lem_nevensmall`, `Papers.arxiv_2512_03273.lem_npow2small`,
  `Papers.arxiv_2512_03273.npow2Offset`,
  `Papers.arxiv_2512_03273.exists_sign_sum_middleLayerVectors_eq_neg_npow2Offset`,
  `Papers.arxiv_2512_03273.gravityCenter_sub_half_npow2Offset_mem_subsetSums`,
  `Papers.arxiv_2512_03273.middleLayerVectors_two`.

## Source correspondence

Formalizes the Appendix and small-case
corollaries for `\label{lem:nevencenter}(2)` and `\label{lem:npow2}` of
`main.tex`.

## Formalization Notes

- In `main.tex`, the bold heading for the `n = 8` table in the
  proof of `\label{lem:npow2small}` is misprinted as `Case $n=4$.` even though `w` and all `22`
  table entries have length `8`. All sign entries and sums in the Appendix tables are exact.
-/

public section

namespace Papers.arxiv_2512_03273

open Function Set Finset
open scoped Pointwise

/-! ### Middle-layer vector sets `V₀^{±}` and `V₀` -/

section MiddleLayer

/-- The signed middle layer `V₀^{±} = {v ∈ {-1, 1}^n | ∑ i, v i = 0}` in `Fin n → ℤ`. -/
def middleLayerPmInt (n : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ ({-1, 1} : Finset ℤ)).filter fun v ↦ ∑ i, v i = 0

/-- Definitional unfolding of `middleLayerPmInt`. -/
theorem middleLayerPmInt_def (n : ℕ) :
    middleLayerPmInt n =
      (Fintype.piFinset fun _ : Fin n ↦ ({-1, 1} : Finset ℤ)).filter fun v ↦ ∑ i, v i = 0 := by
  rfl

/-- Membership characterization for `middleLayerPmInt`. -/
@[simp, grind =]
theorem mem_middleLayerPmInt_iff {n : ℕ} {v : Fin n → ℤ} :
    v ∈ middleLayerPmInt n ↔ (∀ i, v i = 1 ∨ v i = -1) ∧ ∑ i, v i = 0 := by
  simp only [middleLayerPmInt_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert,
    Finset.mem_singleton]
  exact and_congr_left' (forall_congr' fun _ ↦ or_comm)

/-- `middleLayerPmInt n` is closed under negation. -/
theorem neg_mem_middleLayerPmInt_iff {n : ℕ} {v : Fin n → ℤ} :
    -v ∈ middleLayerPmInt n ↔ v ∈ middleLayerPmInt n := by
  simp only [mem_middleLayerPmInt_iff, Pi.neg_apply, Finset.sum_neg_distrib, neg_eq_zero]
  exact and_congr_left' (forall_congr' fun _ ↦ by omega)

/-- The integer middle layer `V₀ = {v ∈ {-1, 1}^n | v 0 = 1 ∧ ∑ i, v i = 0}` in `Fin n → ℤ`. -/
def middleLayerInt (n : ℕ) : Finset (Fin n → ℤ) :=
  (middleLayerPmInt n).filter fun v ↦ if h : 0 < n then v ⟨0, h⟩ = 1 else False

/-- Definitional unfolding of `middleLayerInt`. -/
theorem middleLayerInt_def (n : ℕ) :
    middleLayerInt n =
      (middleLayerPmInt n).filter fun v ↦ if h : 0 < n then v ⟨0, h⟩ = 1 else False := by rfl

/-- Membership characterization for `middleLayerInt`. -/
@[simp, grind =]
theorem mem_middleLayerInt_iff {n : ℕ} {v : Fin n → ℤ} :
    v ∈ middleLayerInt n ↔
      (∀ i, v i = 1 ∨ v i = -1) ∧ (∃ h : 0 < n, v ⟨0, h⟩ = 1) ∧ ∑ i, v i = 0 := by
  simp only [middleLayerInt_def, Finset.mem_filter, mem_middleLayerPmInt_iff]
  split_ifs with h
  · exact ⟨fun ⟨⟨h1, hs⟩, h0⟩ ↦ ⟨h1, ⟨h, h0⟩, hs⟩, fun ⟨h1, ⟨_, h0⟩, hs⟩ ↦ ⟨⟨h1, hs⟩, h0⟩⟩
  · simp [h]

/-- Every element of `middleLayerInt n` belongs to `middleLayerPmInt n`. -/
theorem middleLayerInt_subset_middleLayerPmInt (n : ℕ) :
    middleLayerInt n ⊆ middleLayerPmInt n := Finset.filter_subset _ _

/-- For `0 < n`, `middleLayerInt n` and `(middleLayerInt n).image Neg.neg` are disjoint. -/
theorem disjoint_middleLayerInt_neg {n : ℕ} (hn : 0 < n) :
    Disjoint (middleLayerInt n) ((middleLayerInt n).image Neg.neg) := by
  rw [Finset.disjoint_left]
  intro v hv hvn
  obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hvn
  have hv0 : v ⟨0, hn⟩ = 1 := (mem_middleLayerInt_iff.mp hv).2.1.choose_spec
  have hu0 : u ⟨0, hn⟩ = 1 := (mem_middleLayerInt_iff.mp hu).2.1.choose_spec
  rw [← huv, Pi.neg_apply, hu0] at hv0
  omega

/-- For `0 < n`, `V₀^{±}` decomposes as `V₀ ∪ -V₀`. -/
theorem middleLayerPmInt_eq_union {n : ℕ} (hn : 0 < n) :
    middleLayerPmInt n = middleLayerInt n ∪ (middleLayerInt n).image Neg.neg := by
  ext v
  simp only [Finset.mem_union, Finset.mem_image, mem_middleLayerPmInt_iff, mem_middleLayerInt_iff]
  constructor
  · rintro ⟨hv1, hvsum⟩
    rcases hv1 ⟨0, hn⟩ with h0 | h0
    · exact Or.inl ⟨hv1, ⟨hn, h0⟩, hvsum⟩
    · refine Or.inr ⟨-v, ⟨fun i ↦ ?_, ⟨hn, by simp [h0]⟩, by simp [hvsum]⟩, neg_neg v⟩
      rcases hv1 i with hi | hi <;> [exact Or.inr (by simp [hi]); exact Or.inl (by simp [hi])]
  · rintro (⟨hv1, _, hvsum⟩ | ⟨u, ⟨hu1, _, husum⟩, rfl⟩)
    · exact ⟨hv1, hvsum⟩
    · refine ⟨fun i ↦ ?_, by simp [husum]⟩
      rcases hu1 i with hi | hi <;> [exact Or.inr (by simp [hi]); exact Or.inl (by simp [hi])]

/-- The real middle layer `V₀ = {v ∈ {-1, 1}^n | v 0 = 1 ∧ ∑ i, v i = 0}` in `Fin n → ℝ`. -/
noncomputable def middleLayerVectors (n : ℕ) : Finset (Fin n → ℝ) :=
  (middleLayerInt n).map
    ⟨fun v i ↦ (v i : ℝ), fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)⟩

/-- Definitional unfolding of `middleLayerVectors`. -/
theorem middleLayerVectors_def (n : ℕ) :
    middleLayerVectors n = (middleLayerInt n).map
      ⟨fun v i ↦ (v i : ℝ), fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)⟩ := by
  rfl

/-- Membership characterization for `middleLayerVectors`. -/
@[simp, grind =]
theorem mem_middleLayerVectors_iff {n : ℕ} {v : Fin n → ℝ} :
    v ∈ middleLayerVectors n ↔
      (∀ i, v i = 1 ∨ v i = -1) ∧ (∃ h : 0 < n, v ⟨0, h⟩ = 1) ∧ ∑ i, v i = 0 := by
  classical
  simp only [middleLayerVectors_def, Finset.mem_map, mem_middleLayerInt_iff]
  constructor
  · rintro ⟨u, ⟨hu1, ⟨h, hu0⟩, husum⟩, huv⟩
    change (fun i ↦ (u i : ℝ)) = v at huv; subst huv
    refine ⟨fun i ↦ ?_, ⟨h, by simp [hu0]⟩, ?_⟩
    · rcases hu1 i with hi | hi <;> [left; right] <;> simp [hi]
    · have : ((∑ i : Fin n, u i : ℤ) : ℝ) = 0 := by exact_mod_cast husum
      simpa using this
  · rintro ⟨hv1, ⟨h, hv0⟩, hvsum⟩
    have hm1 : (-1 : ℝ) ≠ 1 := by norm_num
    refine ⟨fun i ↦ if v i = 1 then 1 else -1, ⟨fun i ↦ ?_, ⟨h, by simp [hv0]⟩, ?_⟩, ?_⟩
    · dsimp only; split_ifs <;> simp
    · have hcast : ((∑ i : Fin n, (if v i = 1 then (1 : ℤ) else -1) : ℤ) : ℝ) = 0 := by
        simpa [← hvsum] using Finset.sum_congr rfl fun i _ ↦ by
          rcases hv1 i with hi | hi <;> simp [hi, hm1]
      exact_mod_cast hcast
    · ext i; change ((if v i = 1 then (1 : ℤ) else -1 : ℤ) : ℝ) = v i
      rcases hv1 i with hi | hi <;> simp [hi, hm1]

/-- Lifting an integer sign assignment on `middleLayerInt n` to `middleLayerVectors n`. -/
theorem exists_real_sign_sum_of_int {n : ℕ} {w : Fin n → ℤ}
    (h : ∃ σ : (Fin n → ℤ) → ℤ,
      (∀ v ∈ middleLayerInt n, σ v = 1 ∨ σ v = -1) ∧ ∑ v ∈ middleLayerInt n, σ v • v = w) :
    ∃ ε : (Fin n → ℝ) → ℝ,
      (∀ v ∈ middleLayerVectors n, ε v = 1 ∨ ε v = -1) ∧
        ∑ v ∈ middleLayerVectors n, ε v • v = fun i ↦ (w i : ℝ) := by
  classical
  obtain ⟨σ, hσ1, hσsum⟩ := h
  have hm1 : (-1 : ℝ) ≠ 1 := by norm_num
  let ε : (Fin n → ℝ) → ℝ := fun v ↦ (σ (fun i ↦ if v i = 1 then 1 else -1) : ℝ)
  have hback : ∀ {u : Fin n → ℤ}, (∀ i, u i = 1 ∨ u i = -1) →
      (fun i ↦ if ((u i : ℝ) = 1) then (1 : ℤ) else -1) = u := fun hu1 ↦ by
    ext i; rcases hu1 i with hi | hi <;> simp [hi, hm1]
  refine ⟨ε, ?_, ?_⟩
  · intro v hv
    rw [middleLayerVectors_def] at hv
    obtain ⟨u, hu, huv⟩ := Finset.mem_map.mp hv
    change (fun i ↦ (u i : ℝ)) = v at huv; subst huv
    dsimp only [ε]; rw [hback (mem_middleLayerInt_iff.mp hu).1]
    rcases hσ1 u hu with h1 | h1 <;> [left; right] <;> simp [h1]
  · rw [middleLayerVectors_def, Finset.sum_map]
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hwi : (∑ u ∈ middleLayerInt n, σ u * u i : ℤ) = w i := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hσsum i
    rw [← hwi]
    push_cast
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    change ε (fun j ↦ (u j : ℝ)) * (u i : ℝ) = (σ u : ℝ) * (u i : ℝ)
    simp only [ε, hback (mem_middleLayerInt_iff.mp hu).1]

/-- For `0 < n`, an antisymmetric sign sum `2 • w` over `middleLayerPmInt n` halves to `w` over
`middleLayerInt n`. -/
theorem sum_middleLayerInt_of_sum_middleLayerPmInt {n : ℕ} (hn : 0 < n)
    {σ : (Fin n → ℤ) → ℤ} (hanti : ∀ v ∈ middleLayerPmInt n, σ (-v) = -σ v)
    {w : Fin n → ℤ} (hsum : ∑ v ∈ middleLayerPmInt n, σ v • v = 2 • w) :
    ∑ v ∈ middleLayerInt n, σ v • v = w := by
  have himg : ∑ v ∈ (middleLayerInt n).image Neg.neg, σ v • v =
      ∑ v ∈ middleLayerInt n, σ v • v := by
    rw [Finset.sum_image (fun a _ b _ h ↦ neg_inj.mp h)]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hanti v (middleLayerInt_subset_middleLayerPmInt n hv), neg_smul, smul_neg, neg_neg]
  rw [middleLayerPmInt_eq_union hn, Finset.sum_union (disjoint_middleLayerInt_neg hn), himg,
    ← two_nsmul] at hsum
  ext i
  have hcoord := congrFun hsum i
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at hcoord
  omega

end MiddleLayer

/-! ### Algebraic cyclic-shift `ρ`-orbit reduction -/

section CyclicOrbits

/-- Coordinate rotation `ρ(v) = (v 1, v 2, ..., v (n - 1), v 0)` on `Fin n → ℤ`. -/
def cyclicShift {n : ℕ} (v : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ v ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Definitional unfolding of `cyclicShift`. -/
theorem cyclicShift_def {n : ℕ} (v : Fin n → ℤ) :
    cyclicShift v = fun i ↦ v ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  rfl

/-- Coordinatewise evaluation of `cyclicShift`. -/
@[simp, grind =]
theorem cyclicShift_apply {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    cyclicShift v i = v ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by rfl

/-- Iterating `cyclicShift` `k` times shifts coordinate indices by `k` modulo `n`. -/
@[simp]
theorem cyclicShift_iterate_apply {n : ℕ} (v : Fin n → ℤ) (k : ℕ) (i : Fin n) :
    (cyclicShift^[k] v) i = v ⟨(i.1 + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  induction k generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', cyclicShift_apply, ih]
    congr 1; ext; simp only [Nat.mod_add_mod, add_assoc, Nat.add_comm 1 k]

/-- `cyclicShift` commutes with negation. -/
@[simp]
theorem cyclicShift_neg {n : ℕ} (v : Fin n → ℤ) : cyclicShift (-v) = -cyclicShift v := by
  ext i; simp

/-- Iterated `cyclicShift` commutes with negation. -/
@[simp]
theorem cyclicShift_iterate_neg {n : ℕ} (v : Fin n → ℤ) (k : ℕ) :
    cyclicShift^[k] (-v) = -(cyclicShift^[k] v) := by ext i; simp

/-- Shifting `n` times returns the original vector. -/
@[simp]
theorem cyclicShift_iterate_n {n : ℕ} (v : Fin n → ℤ) : cyclicShift^[n] v = v := by
  ext i; simp [Nat.mod_eq_of_lt i.isLt]

/-- Iterating `cyclicShift` depends only on `k % n`. -/
theorem cyclicShift_iterate_mod {n : ℕ} (v : Fin n → ℤ) (k : ℕ) :
    cyclicShift^[k] v = cyclicShift^[k % n] v := by ext i; simp [Nat.add_mod]

/-- `cyclicShift` preserves `middleLayerPmInt n`. -/
theorem cyclicShift_mem_middleLayerPmInt_iff {n : ℕ} {v : Fin n → ℤ} :
    cyclicShift v ∈ middleLayerPmInt n ↔ v ∈ middleLayerPmInt n := by
  by_cases hn : 0 < n
  · have : NeZero n := ⟨hn.ne'⟩
    have hshift : ∀ i : Fin n,
        (⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = Equiv.addRight (1 : Fin n) i := fun i ↦ by
      ext; simp [Fin.add_def]
    simp only [mem_middleLayerPmInt_iff, cyclicShift_apply]
    have hsum : (∑ i : Fin n, v ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩) = ∑ i : Fin n, v i := by
      calc (∑ i : Fin n, v ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩)
          = ∑ i : Fin n, v (Equiv.addRight (1 : Fin n) i) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hshift]
        _ = ∑ i : Fin n, v i := Equiv.sum_comp (Equiv.addRight (1 : Fin n)) v
    rw [hsum]
    exact and_congr_left' ⟨fun h i ↦ by simpa [hshift] using h (i - 1), fun h _ ↦ h _⟩
  · have hn0 : n = 0 := by omega
    subst hn0; simp [mem_middleLayerPmInt_iff]

/-- Iterated `cyclicShift` preserves `middleLayerPmInt n`. -/
theorem cyclicShift_iterate_mem_middleLayerPmInt_iff {n : ℕ} {v : Fin n → ℤ} {k : ℕ} :
    cyclicShift^[k] v ∈ middleLayerPmInt n ↔ v ∈ middleLayerPmInt n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', cyclicShift_mem_middleLayerPmInt_iff, ih]

/-- The `ρ`-orbit of `v` in `Fin n → ℤ`. -/
def cyclicOrbit (n : ℕ) (v : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  (Finset.univ : Finset (Fin n)).image fun k ↦ cyclicShift^[k.1] v

/-- Definitional unfolding of `cyclicOrbit`. -/
theorem cyclicOrbit_def (n : ℕ) (v : Fin n → ℤ) :
    cyclicOrbit n v = (Finset.univ : Finset (Fin n)).image fun k ↦ cyclicShift^[k.1] v := by rfl

/-- Membership characterization for `cyclicOrbit`. -/
@[simp, grind =]
theorem mem_cyclicOrbit_iff {n : ℕ} {v w : Fin n → ℤ} :
    w ∈ cyclicOrbit n v ↔ ∃ k : Fin n, cyclicShift^[k.1] v = w := by simp [cyclicOrbit_def]

/-- For `0 < n`, `v` belongs to its own `ρ`-orbit. -/
theorem self_mem_cyclicOrbit {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ) : v ∈ cyclicOrbit n v :=
  mem_cyclicOrbit_iff.mpr ⟨⟨0, hn⟩, rfl⟩

/-- If `w ∈ cyclicOrbit n v`, then `cyclicOrbit n w = cyclicOrbit n v`. -/
theorem cyclicOrbit_eq_of_mem {n : ℕ} {v w : Fin n → ℤ} (hw : w ∈ cyclicOrbit n v) :
    cyclicOrbit n w = cyclicOrbit n v := by
  obtain ⟨k, rfl⟩ := mem_cyclicOrbit_iff.mp hw
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  ext u; simp only [mem_cyclicOrbit_iff]
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨⟨(m.1 + k.1) % n, Nat.mod_lt _ hn⟩, ?_⟩
    exact (cyclicShift_iterate_mod v (m.1 + k.1)).symm.trans (Function.iterate_add_apply _ _ _ _)
  · rintro ⟨m, rfl⟩
    refine ⟨⟨(m.1 + (n - k.1)) % n, Nat.mod_lt _ hn⟩, ?_⟩
    calc cyclicShift^[(m.1 + (n - k.1)) % n] (cyclicShift^[k.1] v)
        = cyclicShift^[(m.1 + (n - k.1)) % n + k.1] v :=
            (Function.iterate_add_apply _ _ _ _).symm
      _ = cyclicShift^[((m.1 + (n - k.1)) % n + k.1) % n] v := cyclicShift_iterate_mod _ _
      _ = cyclicShift^[(m.1 + (n - k.1) + k.1) % n] v := by simp only [Nat.mod_add_mod]
      _ = cyclicShift^[(m.1 + n) % n] v := by rw [Nat.add_assoc, Nat.sub_add_cancel k.isLt.le]
      _ = cyclicShift^[m.1] v := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]

/-- The `ρ`-orbit of `-v` is the negation image of the `ρ`-orbit of `v`. -/
theorem cyclicOrbit_neg {n : ℕ} (v : Fin n → ℤ) :
    cyclicOrbit n (-v) = (cyclicOrbit n v).image Neg.neg := by
  ext w; simp only [mem_cyclicOrbit_iff, Finset.mem_image]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨cyclicShift^[k.1] v, ⟨k, rfl⟩, hk ▸ (cyclicShift_iterate_neg v k.1).symm⟩,
    fun ⟨_, ⟨k, rfl⟩, h⟩ ↦ ⟨k, h ▸ cyclicShift_iterate_neg v k.1⟩⟩

/-- Self-negation (`-v ∈ cyclicOrbit n v`) is constant along each `ρ`-orbit. -/
theorem neg_mem_cyclicOrbit_of_mem {n : ℕ} {v w : Fin n → ℤ} (hw : w ∈ cyclicOrbit n v) :
    -w ∈ cyclicOrbit n w ↔ -v ∈ cyclicOrbit n v := by
  have hn : 0 < n := by obtain ⟨k, _⟩ := mem_cyclicOrbit_iff.mp hw; exact Nat.zero_lt_of_lt k.isLt
  have hiff : ∀ x : Fin n → ℤ, (-x ∈ cyclicOrbit n x ↔ cyclicOrbit n (-x) = cyclicOrbit n x) :=
    fun x ↦ ⟨fun h ↦ cyclicOrbit_eq_of_mem h, fun h ↦ h ▸ self_mem_cyclicOrbit hn (-x)⟩
  rw [hiff w, hiff v]
  have hneg : -w ∈ cyclicOrbit n (-v) := by rw [cyclicOrbit_neg]; exact Finset.mem_image_of_mem _ hw
  rw [cyclicOrbit_eq_of_mem hneg, cyclicOrbit_eq_of_mem hw]

/-- Every element of a `ρ`-orbit starting in `middleLayerPmInt n` stays in `middleLayerPmInt n`. -/
theorem cyclicOrbit_subset_middleLayerPmInt {n : ℕ} {v : Fin n → ℤ}
    (hv : v ∈ middleLayerPmInt n) : cyclicOrbit n v ⊆ middleLayerPmInt n := fun _ hw ↦ by
  obtain ⟨k, rfl⟩ := mem_cyclicOrbit_iff.mp hw
  exact cyclicShift_iterate_mem_middleLayerPmInt_iff.mpr hv

/-- **(a) Orbit sum vanishing**: for every `n > 0` and `v ∈ V₀^{±}`, the sum of all vectors in
the `ρ`-orbit of `v` is `0`. -/
theorem sum_cyclicOrbit_eq_zero {n : ℕ} (hn : 0 < n) {v : Fin n → ℤ}
    (hv : v ∈ middleLayerPmInt n) : ∑ u ∈ cyclicOrbit n v, u = 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  let stab : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ cyclicShift^[k.1] v = v
  have hstab_pos : 0 < stab.card := Finset.card_pos.mpr ⟨0, by simp [stab]⟩
  have hfiber_card : ∀ u ∈ cyclicOrbit n v,
      (Finset.univ.filter fun k : Fin n ↦ cyclicShift^[k.1] v = u).card = stab.card := by
    intro u hu
    obtain ⟨k₀, rfl⟩ := mem_cyclicOrbit_iff.mp hu
    refine Finset.card_bij (fun k _ ↦ k - k₀) ?_ (fun _ _ _ _ h ↦ sub_left_injective h) ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hk ⊢
      have hkmod : ((k - k₀).1 + k₀.1) % n = k.1 := by
        simpa only [Fin.add_def] using congrArg Fin.val (sub_add_cancel k k₀)
      have hcomm : cyclicShift^[(k - k₀).1] (cyclicShift^[k₀.1] v) = cyclicShift^[k.1] v := by
        calc cyclicShift^[(k - k₀).1] (cyclicShift^[k₀.1] v)
            = cyclicShift^[(k - k₀).1 + k₀.1] v := (Function.iterate_add_apply _ _ _ _).symm
          _ = cyclicShift^[((k - k₀).1 + k₀.1) % n] v := cyclicShift_iterate_mod v _
          _ = cyclicShift^[k.1] v := by rw [hkmod]
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply] at hcomm
      have hinv : ∀ x, cyclicShift^[n - k₀.1] (cyclicShift^[k₀.1] x) = x := fun x ↦ by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel k₀.isLt.le, cyclicShift_iterate_n]
      simpa [hinv] using congrArg (cyclicShift^[n - k₀.1]) (hcomm.trans hk)
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hm
      refine ⟨m + k₀, ?_, add_sub_cancel_right m k₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hadd : (m + k₀).1 = (k₀.1 + m.1) % n := by simp [Fin.add_def, add_comm]
      rw [hadd, ← cyclicShift_iterate_mod, Function.iterate_add_apply, hm]
  have hsum_univ : (∑ k : Fin n, cyclicShift^[k.1] v) = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.zero_apply, cyclicShift_iterate_apply]
    have hshift : (∑ k : Fin n, v ⟨(i.1 + k.1) % n, Nat.mod_lt _ hn⟩) =
        ∑ k : Fin n, v (Equiv.addLeft i k) :=
      Finset.sum_congr rfl fun k _ ↦ rfl
    rw [hshift, Equiv.sum_comp (Equiv.addLeft i) v]
    exact (mem_middleLayerPmInt_iff.mp hv).2
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := cyclicOrbit n v)
    (g := fun k : Fin n ↦ cyclicShift^[k.1] v) (f := fun k : Fin n ↦ cyclicShift^[k.1] v)
    (fun k _ ↦ mem_cyclicOrbit_iff.mpr ⟨k, rfl⟩)
  rw [hsum_univ] at hfib
  have hgroup : (∑ u ∈ cyclicOrbit n v,
      ∑ _k ∈ Finset.univ.filter (fun k : Fin n ↦ cyclicShift^[k.1] v = u), u) =
      stab.card • ∑ u ∈ cyclicOrbit n v, u := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun u hu ↦ by rw [Finset.sum_const, hfiber_card u hu]
  have hfib' : (∑ u ∈ cyclicOrbit n v,
      ∑ _k ∈ Finset.univ.filter (fun k : Fin n ↦ cyclicShift^[k.1] v = u), u) = 0 := by
    rw [← hfib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun k hk ↦
      (Finset.mem_filter.mp hk).2.symm
  rw [hgroup] at hfib'
  ext i
  have hcoord := congrFun hfib' i
  simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply, mul_eq_zero] at hcoord
  exact hcoord.resolve_left (Nat.cast_ne_zero.mpr hstab_pos.ne')

/-- Canonical lexicographic orbit representative of `v` in `Lex (Fin n → ℤ)`. -/
private noncomputable def orbitLexRep {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ) : Lex (Fin n → ℤ) :=
  ((cyclicOrbit n v).image toLex).min'
    (Finset.image_nonempty.mpr ⟨v, self_mem_cyclicOrbit hn v⟩)

private lemma orbitLexRep_eq_of_mem {n : ℕ} (hn : 0 < n) {v w : Fin n → ℤ}
    (hw : w ∈ cyclicOrbit n v) : orbitLexRep hn w = orbitLexRep hn v := by
  simp only [orbitLexRep, cyclicOrbit_eq_of_mem hw]

private lemma orbitLexRep_inj_on_orbits {n : ℕ} (hn : 0 < n) {u v : Fin n → ℤ}
    (h : orbitLexRep hn u = orbitLexRep hn v) : u ∈ cyclicOrbit n v := by
  have hmemU : orbitLexRep hn u ∈ (cyclicOrbit n u).image toLex := Finset.min'_mem _ _
  have hmemV : orbitLexRep hn v ∈ (cyclicOrbit n v).image toLex := Finset.min'_mem _ _
  rw [h] at hmemU
  obtain ⟨x, hxU, hxu⟩ := Finset.mem_image.mp hmemU
  obtain ⟨y, hyV, hyv⟩ := Finset.mem_image.mp hmemV
  have hxy : x = y := toLex.injective (hxu.trans hyv.symm)
  subst hxy
  rw [← cyclicOrbit_eq_of_mem hyV, cyclicOrbit_eq_of_mem hxU]
  exact self_mem_cyclicOrbit hn u

/-- Canonical antisymmetric sign for non-self-negating vectors `v` (`-v ∉ cyclicOrbit n v`). -/
noncomputable def nonSelfNegSign {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ) : ℤ :=
  @ite ℤ (orbitLexRep hn v < orbitLexRep hn (-v)) (Classical.propDecidable _) 1 (-1)

/-- `nonSelfNegSign` always takes values in `{1, -1}`. -/
theorem nonSelfNegSign_eq_one_or_neg_one {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ) :
    nonSelfNegSign hn v = 1 ∨ nonSelfNegSign hn v = -1 := by
  dsimp only [nonSelfNegSign]; split_ifs <;> simp

/-- `nonSelfNegSign` is invariant along every `ρ`-orbit. -/
theorem nonSelfNegSign_eq_of_mem_cyclicOrbit {n : ℕ} (hn : 0 < n) {v w : Fin n → ℤ}
    (hw : w ∈ cyclicOrbit n v) : nonSelfNegSign hn w = nonSelfNegSign hn v := by
  have hneg : -w ∈ cyclicOrbit n (-v) := by rw [cyclicOrbit_neg]; exact Finset.mem_image_of_mem _ hw
  rw [nonSelfNegSign, nonSelfNegSign, orbitLexRep_eq_of_mem hn hw, orbitLexRep_eq_of_mem hn hneg]

/-- `nonSelfNegSign` is antisymmetric on every non-self-negating vector. -/
theorem nonSelfNegSign_neg_of_not_mem_cyclicOrbit {n : ℕ} (hn : 0 < n) {v : Fin n → ℤ}
    (hnot : -v ∉ cyclicOrbit n v) : nonSelfNegSign hn (-v) = -nonSelfNegSign hn v := by
  have hne : orbitLexRep hn v ≠ orbitLexRep hn (-v) := fun heq ↦
    hnot (orbitLexRep_inj_on_orbits hn heq.symm)
  dsimp only [nonSelfNegSign]
  rw [neg_neg]
  split_ifs with h1 h2 h2
  · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · rfl
  · rfl
  · exact absurd ((lt_trichotomy (orbitLexRep hn v) (orbitLexRep hn (-v))).resolve_left
      h2 |>.resolve_right h1) hne

/-- **(b) Non-self-negating cancellation**: for any `n > 0`, the `nonSelfNegSign`-weighted sum
over all non-self-negating vectors in `middleLayerPmInt n` is `0`. -/
theorem sum_nonSelfNeg_middleLayerPmInt_eq_zero {n : ℕ} (hn : 0 < n) :
    ∑ v ∈ (middleLayerPmInt n).filter (fun v ↦ -v ∉ cyclicOrbit n v),
      nonSelfNegSign hn v • v = 0 := by
  classical
  let NS := (middleLayerPmInt n).filter (fun v ↦ -v ∉ cyclicOrbit n v)
  have hfib := Finset.sum_fiberwise_of_maps_to (s := NS) (t := NS.image (orbitLexRep hn))
    (g := orbitLexRep hn) (f := fun v ↦ nonSelfNegSign hn v • v)
    (fun v hv ↦ Finset.mem_image_of_mem _ hv)
  rw [← hfib]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  obtain ⟨v, hvNS, rfl⟩ := Finset.mem_image.mp hr
  have hvpm : v ∈ middleLayerPmInt n := (Finset.mem_filter.mp hvNS).1
  have hfilter : NS.filter (fun u ↦ orbitLexRep hn u = orbitLexRep hn v) = cyclicOrbit n v := by
    ext u; simp only [Finset.mem_filter, NS]
    refine ⟨fun ⟨_, hu⟩ ↦ orbitLexRep_inj_on_orbits hn hu, fun hu ↦ ?_⟩
    refine ⟨⟨cyclicOrbit_subset_middleLayerPmInt hvpm hu, ?_⟩, orbitLexRep_eq_of_mem hn hu⟩
    rw [neg_mem_cyclicOrbit_of_mem hu]; exact (Finset.mem_filter.mp hvNS).2
  rw [hfilter]
  have hcongr : ∑ u ∈ cyclicOrbit n v, nonSelfNegSign hn u • u =
      nonSelfNegSign hn v • ∑ u ∈ cyclicOrbit n v, u := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun u hu ↦ by rw [nonSelfNegSign_eq_of_mem_cyclicOrbit hn hu]
  rw [hcongr, sum_cyclicOrbit_eq_zero hn hvpm, smul_zero]

/-- The self-negating vectors in `V₀^{±}`: `{v ∈ middleLayerPmInt n | -v ∈ cyclicOrbit n v}`. -/
def selfNegMiddleLayerInt (n : ℕ) : Finset (Fin n → ℤ) :=
  (middleLayerPmInt n).filter fun v ↦ -v ∈ cyclicOrbit n v

/-- Definitional unfolding of `selfNegMiddleLayerInt`. -/
theorem selfNegMiddleLayerInt_def (n : ℕ) :
    selfNegMiddleLayerInt n = (middleLayerPmInt n).filter fun v ↦ -v ∈ cyclicOrbit n v := by rfl

/-- Membership characterization for `selfNegMiddleLayerInt`. -/
@[simp, grind =]
theorem mem_selfNegMiddleLayerInt_iff {n : ℕ} {v : Fin n → ℤ} :
    v ∈ selfNegMiddleLayerInt n ↔ v ∈ middleLayerPmInt n ∧ -v ∈ cyclicOrbit n v := by
  simp [selfNegMiddleLayerInt_def]

/-- `selfNegMiddleLayerInt n` is closed under negation. -/
theorem neg_mem_selfNegMiddleLayerInt_iff {n : ℕ} {v : Fin n → ℤ} :
    -v ∈ selfNegMiddleLayerInt n ↔ v ∈ selfNegMiddleLayerInt n := by
  simp only [mem_selfNegMiddleLayerInt_iff, neg_mem_middleLayerPmInt_iff, neg_neg]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [cyclicOrbit_neg] at h
    obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp h
    have hneg : u = -v := by simpa using congrArg Neg.neg huw
    rwa [hneg] at hu
  · rw [cyclicOrbit_neg]; exact Finset.mem_image.mpr ⟨-v, h, neg_neg v⟩

/-- `selfNegMiddleLayerInt n` is closed under `cyclicShift`. -/
theorem cyclicShift_mem_selfNegMiddleLayerInt_iff {n : ℕ} (hn : 0 < n) {v : Fin n → ℤ} :
    cyclicShift v ∈ selfNegMiddleLayerInt n ↔ v ∈ selfNegMiddleLayerInt n := by
  simp only [mem_selfNegMiddleLayerInt_iff, cyclicShift_mem_middleLayerPmInt_iff]
  refine and_congr_right fun _ ↦ neg_mem_cyclicOrbit_of_mem
    (mem_cyclicOrbit_iff.mpr ⟨⟨1 % n, Nat.mod_lt 1 hn⟩, by ext i; simp [Nat.add_mod]⟩)

/-- Iterated `cyclicShift` preserves `selfNegMiddleLayerInt n`. -/
theorem cyclicShift_iterate_mem_selfNegMiddleLayerInt_iff {n : ℕ} (hn : 0 < n)
    {v : Fin n → ℤ} {k : ℕ} :
    cyclicShift^[k] v ∈ selfNegMiddleLayerInt n ↔ v ∈ selfNegMiddleLayerInt n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', cyclicShift_mem_selfNegMiddleLayerInt_iff hn, ih]

/-- Reduction of the middle-layer signing problem to `selfNegMiddleLayerInt n`. -/
theorem exists_sign_sum_middleLayerVectors_of_selfNeg {n : ℕ} (hn : 0 < n) (w : Fin n → ℤ)
    (τ : (Fin n → ℤ) → ℤ)
    (hτ1 : ∀ v ∈ selfNegMiddleLayerInt n, τ v = 1 ∨ τ v = -1)
    (hτanti : ∀ v ∈ selfNegMiddleLayerInt n, τ (-v) = -τ v)
    (hτsum : ∑ v ∈ selfNegMiddleLayerInt n, τ v • v = 2 • w) :
    ∃ ε : (Fin n → ℝ) → ℝ,
      (∀ v ∈ middleLayerVectors n, ε v = 1 ∨ ε v = -1) ∧
        ∑ v ∈ middleLayerVectors n, ε v • v = fun i ↦ (w i : ℝ) := by
  classical
  let σ : (Fin n → ℤ) → ℤ := fun v ↦ if -v ∈ cyclicOrbit n v then τ v else nonSelfNegSign hn v
  refine exists_real_sign_sum_of_int ⟨σ, ?_, ?_⟩
  · intro v hv; dsimp only [σ]; split_ifs with hself
    · exact hτ1 v (mem_selfNegMiddleLayerInt_iff.mpr
        ⟨middleLayerInt_subset_middleLayerPmInt n hv, hself⟩)
    · exact nonSelfNegSign_eq_one_or_neg_one hn v
  · refine sum_middleLayerInt_of_sum_middleLayerPmInt hn ?_ ?_
    · intro v hvpm; by_cases hself : -v ∈ cyclicOrbit n v
      · have hneg_self : -(-v) ∈ cyclicOrbit n (-v) :=
          (mem_selfNegMiddleLayerInt_iff.mp (neg_mem_selfNegMiddleLayerInt_iff.mpr
            (mem_selfNegMiddleLayerInt_iff.mpr ⟨hvpm, hself⟩))).2
        dsimp only [σ]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hself h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hneg_self h)]
        exact hτanti v (mem_selfNegMiddleLayerInt_iff.mpr ⟨hvpm, hself⟩)
      · have hneg_not : -(-v) ∉ cyclicOrbit n (-v) := by
          intro h; rw [neg_neg, cyclicOrbit_neg] at h
          obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp h
          have : u = -v := by simpa using congrArg Neg.neg huw
          exact hself (this ▸ hu)
        dsimp only [σ]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hself),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hneg_not)]
        exact nonSelfNegSign_neg_of_not_mem_cyclicOrbit hn hself
    · have hpart := Finset.sum_filter_add_sum_filter_not (middleLayerPmInt n)
        (fun v ↦ -v ∈ cyclicOrbit n v) (fun v ↦ σ v • v)
      have hself_sum :
          (∑ v ∈ (middleLayerPmInt n).filter (fun v ↦ -v ∈ cyclicOrbit n v), σ v • v) =
          ∑ v ∈ selfNegMiddleLayerInt n, τ v • v := by
        rw [selfNegMiddleLayerInt_def]
        exact Finset.sum_congr rfl fun v hv ↦ by
          dsimp only [σ]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_filter.mp hv).2 h)]
      have hnon_sum :
          (∑ v ∈ (middleLayerPmInt n).filter (fun v ↦ ¬ -v ∈ cyclicOrbit n v), σ v • v) =
          ∑ v ∈ (middleLayerPmInt n).filter (fun v ↦ -v ∉ cyclicOrbit n v),
            nonSelfNegSign hn v • v :=
        Finset.sum_congr rfl fun v hv ↦ by
          dsimp only [σ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_filter.mp hv).2)]
      rw [← hpart, hself_sum, hnon_sum, hτsum, sum_nonSelfNeg_middleLayerPmInt_eq_zero hn, add_zero]

/-- Shifting a self-negating sign assignment by `ρ⁻¹` shifts the resulting sum `w` by `ρ`. -/
theorem exists_sign_sum_middleLayerVectors_cyclicShift {n : ℕ} (hn : 0 < n) (w : Fin n → ℤ)
    (τ : (Fin n → ℤ) → ℤ)
    (hτ1 : ∀ v ∈ selfNegMiddleLayerInt n, τ v = 1 ∨ τ v = -1)
    (hτanti : ∀ v ∈ selfNegMiddleLayerInt n, τ (-v) = -τ v)
    (hτsum : ∑ v ∈ selfNegMiddleLayerInt n, τ v • v = 2 • w) :
    ∃ ε : (Fin n → ℝ) → ℝ,
      (∀ v ∈ middleLayerVectors n, ε v = 1 ∨ ε v = -1) ∧
        ∑ v ∈ middleLayerVectors n, ε v • v = fun i ↦ (cyclicShift w i : ℝ) := by
  let τ' : (Fin n → ℤ) → ℤ := fun v ↦ τ (cyclicShift^[n - 1] v)
  have hinv1 : ∀ x : Fin n → ℤ, cyclicShift (cyclicShift^[n - 1] x) = x := fun x ↦
    (Function.iterate_succ_apply' cyclicShift (n - 1) x).symm.trans
      (by rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hn, cyclicShift_iterate_n])
  have hinv2 : ∀ x : Fin n → ℤ, cyclicShift^[n - 1] (cyclicShift x) = x := fun x ↦
    (Function.iterate_succ_apply cyclicShift (n - 1) x).symm.trans
      (by rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hn, cyclicShift_iterate_n])
  refine exists_sign_sum_middleLayerVectors_of_selfNeg hn (cyclicShift w) τ'
    (fun v hv ↦ hτ1 _ ((cyclicShift_iterate_mem_selfNegMiddleLayerInt_iff hn).mpr hv))
    (fun v hv ↦ by
      rw [show τ' (-v) = τ (-(cyclicShift^[n - 1] v)) by simp [τ']]
      exact hτanti _ ((cyclicShift_iterate_mem_selfNegMiddleLayerInt_iff hn).mpr hv)) ?_
  have hbij : ∑ v ∈ selfNegMiddleLayerInt n, τ' v • v =
      ∑ u ∈ selfNegMiddleLayerInt n, τ u • cyclicShift u :=
    Finset.sum_bij (fun v _ ↦ cyclicShift^[n - 1] v)
      (fun v hv ↦ (cyclicShift_iterate_mem_selfNegMiddleLayerInt_iff hn).mpr hv)
      (fun a _ b _ hab ↦ by simpa [hinv1] using congrArg cyclicShift hab)
      (fun u hu ↦ ⟨cyclicShift u, (cyclicShift_mem_selfNegMiddleLayerInt_iff hn).mpr hu, hinv2 u⟩)
      (fun v _ ↦ by dsimp only [τ']; congr 1; exact (hinv1 v).symm)
  rw [hbij]
  have hlin : (∑ u ∈ selfNegMiddleLayerInt n, τ u • cyclicShift u) =
      cyclicShift (∑ u ∈ selfNegMiddleLayerInt n, τ u • u) := by
    ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cyclicShift_apply]
  rw [hlin, hτsum]
  ext i; simp [cyclicShift_apply]

end CyclicOrbits

/-! ### Characterization and parameterization of self-negating vectors -/

section SelfNegCharacterization

private lemma cyclicShift_iterate_mul_of_eq_neg {n m : ℕ} {v : Fin n → ℤ}
    (hm : cyclicShift^[m] v = -v) (t : ℕ) :
    cyclicShift^[t * m] v = if Even t then v else -v := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih]
    by_cases ht : Even t
    · have htp : ¬ Even (t + 1) := by simpa [Nat.even_add_one] using ht
      simp [ht, htp, hm]
    · have htp : Even (t + 1) := by simpa [Nat.even_add_one] using ht
      simp [ht, htp, hm]

private lemma cyclicShift_iterate_mul_of_eq {n m : ℕ} {v : Fin n → ℤ}
    (hm : cyclicShift^[m] v = v) (t : ℕ) : cyclicShift^[t * m] v = v := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hm]

private lemma cyclicShift_iterate_eq_neg_mul_odd {n d k : ℕ} {v : Fin n → ℤ}
    (hd : cyclicShift^[d] v = -v) (hk : Odd k) : cyclicShift^[k * d] v = -v := by
  rw [cyclicShift_iterate_mul_of_eq_neg hd k,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hk))]

private lemma cyclicShift_iterate_eq_self_mul_even {n d k : ℕ} {v : Fin n → ℤ}
    (hd : cyclicShift^[d] v = -v) (hk : Even k) : cyclicShift^[k * d] v = v := by
  rw [cyclicShift_iterate_mul_of_eq_neg hd k, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]

private lemma vec_ne_neg_of_pm_one {n : ℕ} (hn : 0 < n) {v : Fin n → ℤ}
    (hv : ∀ i, v i = 1 ∨ v i = -1) : v ≠ -v := by
  intro h; have h0 := congrFun h ⟨0, hn⟩; simp only [Pi.neg_apply] at h0
  rcases hv ⟨0, hn⟩ with h1 | h1 <;> omega

/-- **(c) Characterization of self-negating vectors**: for `n > 0` and `v ∈ {-1, 1}^n`,
`-v ∈ cyclicOrbit n v` iff there exists `g` with `2 * g ∣ n` and `ρ^[g] v = -v`. -/
theorem neg_mem_cyclicOrbit_iff {n : ℕ} (hn : 0 < n) {v : Fin n → ℤ}
    (hv : ∀ i, v i = 1 ∨ v i = -1) :
    -v ∈ cyclicOrbit n v ↔ ∃ g : ℕ, 2 * g ∣ n ∧ cyclicShift^[g] v = -v := by
  have hvne : v ≠ -v := vec_ne_neg_of_pm_one hn hv
  constructor
  · intro hmem
    obtain ⟨⟨k, hklt⟩, hk⟩ := mem_cyclicOrbit_iff.mp hmem
    have hk_pos : 0 < k := by
      by_contra h0; obtain rfl : k = 0 := by omega
      exact hvne (by simpa using hk)
    let g := Nat.gcd k n
    obtain ⟨a, ha⟩ := Nat.gcd_dvd_left k n
    obtain ⟨b, hb⟩ := Nat.gcd_dvd_right k n
    have hbez : (g : ℤ) = (k : ℤ) * Nat.gcdA k n + (n : ℤ) * Nat.gcdB k n :=
      Nat.gcd_eq_gcd_ab k n
    let r : ℤ := Nat.gcdA k n % (n : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hn.ne')
    have hr_lt : r < n := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hn)
    let p : ℕ := if r = 0 then n else r.toNat
    have hp_pos : 0 < p := by dsimp only [p]; split_ifs <;> omega
    have hpk_ge : g ≤ p * k :=
      (Nat.le_of_dvd hk_pos ⟨a, ha⟩).trans (Nat.le_mul_of_pos_left k hp_pos)
    have hp_mod : (p : ℤ) % (n : ℤ) = r := by
      dsimp only [p]; split_ifs with hr0
      · simp [hr0]
      · rw [Int.ofNat_toNat, max_eq_left hr_nonneg]; exact Int.emod_eq_of_lt hr_nonneg hr_lt
    have hdvd_int : (n : ℤ) ∣ ((p : ℤ) * k - g) := by
      have hdiff : ((p : ℤ) - Nat.gcdA k n) % (n : ℤ) = 0 := by
        rw [Int.sub_emod, hp_mod]; simp [r]
      obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hdiff
      rw [eq_add_of_sub_eq' ht, add_mul, hbez]; exact ⟨t * k - Nat.gcdB k n, by ring⟩
    obtain ⟨q, hq⟩ : n ∣ (p * k - g) := by
      have hcast : ((p * k - g : ℕ) : ℤ) = (p : ℤ) * k - g := by
        rw [Nat.cast_sub hpk_ge, Nat.cast_mul]
      rw [← hcast] at hdvd_int; exact Int.natCast_dvd_natCast.mp hdvd_int
    have hpk_eq : p * k = n * q + g := by omega
    have hg_eq : cyclicShift^[g] v = if Even p then v else -v := by
      have hlhs := cyclicShift_iterate_mul_of_eq_neg hk p
      rw [hpk_eq, add_comm, Function.iterate_add_apply, mul_comm n q,
        cyclicShift_iterate_mul_of_eq (cyclicShift_iterate_n v) q] at hlhs
      exact hlhs
    have hg_neg : cyclicShift^[g] v = -v := by
      by_cases hp : Even p
      · exfalso; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)] at hg_eq
        have hka := cyclicShift_iterate_mul_of_eq hg_eq a
        rw [← mul_comm g a, ← ha, hk] at hka; exact hvne hka.symm
      · rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)] at hg_eq
    have hb_even : Even b := by
      by_contra hbo
      have hvb := cyclicShift_iterate_mul_of_eq_neg hg_neg b
      rw [mul_comm b g, ← hb, cyclicShift_iterate_n,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hbo)] at hvb
      exact hvne hvb
    obtain ⟨c, hc⟩ := even_iff_two_dvd.mp hb_even
    exact ⟨g, ⟨c, by rw [hb, hc]; ring⟩, hg_neg⟩
  · rintro ⟨g, hgn, hg⟩
    have hg_le : 2 * g ≤ n := Nat.le_of_dvd hn hgn
    exact mem_cyclicOrbit_iff.mpr ⟨⟨g, by omega⟩, hg⟩

/-- Map `Bool` to `±1 : ℤ`. -/
def boolToSign (b : Bool) : ℤ := if b then 1 else -1

@[simp, grind =]
theorem boolToSign_not (b : Bool) : boolToSign (!b) = -boolToSign b := by cases b <;> rfl

/-- Expand a length-`g` Boolean pattern into a length-`n` alternating-period vector in `{-1, 1}^n`.
-/
def expandHalfPeriod (n g : ℕ) (b : Fin g → Bool) : Fin n → ℤ :=
  fun i ↦ if hg : 0 < g then
    (if (i.1 / g) % 2 = 0 then (1 : ℤ) else -1) * boolToSign (b ⟨i.1 % g, Nat.mod_lt _ hg⟩)
  else 0

/-- Coordinatewise evaluation of `expandHalfPeriod` when `0 < g`. -/
@[simp, grind =]
theorem expandHalfPeriod_apply {n g : ℕ} (hg : 0 < g) (b : Fin g → Bool) (i : Fin n) :
    expandHalfPeriod n g b i =
      (if (i.1 / g) % 2 = 0 then (1 : ℤ) else -1) * boolToSign (b ⟨i.1 % g, Nat.mod_lt _ hg⟩) := by
  simp [expandHalfPeriod, hg]

/-- Bitwise negation of `b` negates `expandHalfPeriod n g b`. -/
@[simp]
theorem expandHalfPeriod_not {n g : ℕ} (b : Fin g → Bool) :
    expandHalfPeriod n g (fun j ↦ !b j) = -expandHalfPeriod n g b := by
  ext i; by_cases hg : 0 < g
  · simp [expandHalfPeriod_apply hg, boolToSign_not]
  · simp [expandHalfPeriod, hg]

/-- Every coordinate of `expandHalfPeriod n g b` lies in `{1, -1}` when `0 < g`. -/
theorem expandHalfPeriod_pm_one {n g : ℕ} (hg : 0 < g) (b : Fin g → Bool) (i : Fin n) :
    expandHalfPeriod n g b i = 1 ∨ expandHalfPeriod n g b i = -1 := by
  rw [expandHalfPeriod_apply hg]
  cases b ⟨i.1 % g, Nat.mod_lt _ hg⟩ <;> split_ifs <;> simp [boolToSign]

private lemma pos_of_two_mul_dvd {n g : ℕ} (hn : 0 < n) (hgn : 2 * g ∣ n) : 0 < g := by
  rcases hgn with ⟨_, hc⟩; by_contra hg0; have : g = 0 := by omega
  subst this; omega

/-- `expandHalfPeriod n g` is injective whenever `2 * g ∣ n` and `0 < n`. -/
theorem expandHalfPeriod_injective {n g : ℕ} (hn : 0 < n) (hgn : 2 * g ∣ n) :
    Function.Injective (expandHalfPeriod n g) := by
  have hg := pos_of_two_mul_dvd hn hgn
  have hgle : g ≤ n := by have := Nat.le_of_dvd hn hgn; omega
  intro b₁ b₂ h; ext j
  have hi := congrFun h ⟨j.1, lt_of_lt_of_le j.isLt hgle⟩
  simp only [expandHalfPeriod_apply hg, Nat.div_eq_of_lt j.isLt, Nat.zero_mod, ↓reduceIte,
    Nat.mod_eq_of_lt j.isLt, one_mul, Fin.eta] at hi
  cases h1 : b₁ j <;> cases h2 : b₂ j <;> simp_all [boolToSign]

/-- When `2 * g ∣ n` and `0 < n`, `ρ^[g] (expandHalfPeriod n g b) = -expandHalfPeriod n g b`. -/
theorem cyclicShift_iterate_expandHalfPeriod {n g : ℕ} (hn : 0 < n) (hgn : 2 * g ∣ n)
    (b : Fin g → Bool) :
    cyclicShift^[g] (expandHalfPeriod n g b) = -expandHalfPeriod n g b := by
  rcases hgn with ⟨m, hm⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hm; omega
  have hg := pos_of_two_mul_dvd hn ⟨m, hm⟩
  have hg_le_n : g ≤ n := by have : 2 * g ≤ n := Nat.le_of_dvd hn ⟨m, hm⟩; omega
  ext i
  rw [cyclicShift_iterate_apply, Pi.neg_apply, expandHalfPeriod_apply hg, expandHalfPeriod_apply hg]
  have hmodg : ((i.1 + g) % n) % g = i.1 % g := by
    rw [Nat.mod_mod_of_dvd _ ⟨2 * m, by linarith⟩]; simp
  have hdiv_parity : (((i.1 + g) % n) / g) % 2 ≠ (i.1 / g) % 2 := by
    by_cases hlt : i.1 + g < n
    · rw [Nat.mod_eq_of_lt hlt, Nat.add_div_right _ hg]; omega
    · have hge : n ≤ i.1 + g := by omega
      have hlt2 : i.1 + g - n < n := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      have hn_eq : 2 * m * g = n := by linarith
      have hdiv_sub : (i.1 + g - n) / g + 2 * m = i.1 / g + 1 := by
        have h1 : i.1 + g - n + 2 * m * g = i.1 + g := by rw [hn_eq]; omega
        have h2 := congrArg (· / g) h1
        rwa [Nat.add_mul_div_right _ _ hg, Nat.add_div_right _ hg] at h2
      omega
  have hsign : (if ((i.1 + g) % n / g) % 2 = 0 then (1 : ℤ) else -1) =
      -(if (i.1 / g) % 2 = 0 then (1 : ℤ) else -1) := by split_ifs <;> omega
  simp only [hmodg, hsign, neg_mul]

/-- Every `expandHalfPeriod n g b` belongs to `middleLayerPmInt n` when `2 * g ∣ n`, `0 < n`. -/
theorem expandHalfPeriod_mem_middleLayerPmInt {n g : ℕ} (hn : 0 < n) (hgn : 2 * g ∣ n)
    (b : Fin g → Bool) : expandHalfPeriod n g b ∈ middleLayerPmInt n := by
  have hg := pos_of_two_mul_dvd hn hgn
  rw [mem_middleLayerPmInt_iff]; refine ⟨expandHalfPeriod_pm_one hg b, ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  let gFin : Fin n := ⟨g % n, Nat.mod_lt g hn⟩
  have hsum : ∑ i : Fin n, (cyclicShift^[g] (expandHalfPeriod n g b)) i =
      ∑ i : Fin n, expandHalfPeriod n g b i := by
    have hcongr : (∑ i : Fin n, (cyclicShift^[g] (expandHalfPeriod n g b)) i) =
        ∑ i : Fin n, expandHalfPeriod n g b (Equiv.addRight gFin i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [cyclicShift_iterate_apply]; congr 1; ext; simp [Fin.add_def, gFin, Nat.add_mod]
    rw [hcongr, Equiv.sum_comp (Equiv.addRight gFin) (expandHalfPeriod n g b)]
  rw [cyclicShift_iterate_expandHalfPeriod hn hgn] at hsum
  simp only [Pi.neg_apply, Finset.sum_neg_distrib] at hsum; omega

/-- Surjectivity of `expandHalfPeriod n g` onto `{v ∈ {-1, 1}^n | ρ^[g] v = -v}`. -/
theorem exists_expandHalfPeriod_of_cyclicShift_iterate_eq_neg {n g : ℕ} (hn : 0 < n)
    (hgn : 2 * g ∣ n) {v : Fin n → ℤ} (hv : ∀ i, v i = 1 ∨ v i = -1)
    (hneg : cyclicShift^[g] v = -v) :
    ∃ b : Fin g → Bool, expandHalfPeriod n g b = v := by
  have hg := pos_of_two_mul_dvd hn hgn
  have hgle : g ≤ n := by have := Nat.le_of_dvd hn hgn; omega
  let b : Fin g → Bool := fun j ↦ decide (v ⟨j.1, lt_of_lt_of_le j.isLt hgle⟩ = 1)
  refine ⟨b, ?_⟩
  have hstep : ∀ q r : ℕ, (hr : r < g) → (hqr : q * g + r < n) →
      v ⟨q * g + r, hqr⟩ =
        (if q % 2 = 0 then (1 : ℤ) else -1) * v ⟨r, lt_of_lt_of_le hr hgle⟩ := by
    intro q; induction q with
    | zero => intro r hr hqr; simp
    | succ q ih =>
      intro r hr hqr
      have hsucc : (q + 1) * g + r = q * g + r + g := by ring
      have hprev : q * g + r < n := by omega
      have hlt_n : q * g + r + g < n := by omega
      have hsh := congrFun hneg ⟨q * g + r, hprev⟩
      rw [cyclicShift_iterate_apply, Pi.neg_apply] at hsh
      have hidx_eq : (⟨(q * g + r + g) % n, Nat.mod_lt _ hn⟩ : Fin n) =
          ⟨(q + 1) * g + r, hqr⟩ := by ext; simp [Nat.mod_eq_of_lt hlt_n, hsucc]
      rw [hidx_eq] at hsh
      have hih := ih r hr hprev
      have hneg' : v ⟨(q + 1) * g + r, hqr⟩ = -v ⟨q * g + r, hprev⟩ := by omega
      rw [hneg', hih]; split_ifs <;> omega
  ext i; rw [expandHalfPeriod_apply hg]
  have hdivmod : i.1 / g * g + i.1 % g = i.1 := by rw [mul_comm]; exact Nat.div_add_mod i.1 g
  have hlt : i.1 / g * g + i.1 % g < n := by rw [hdivmod]; exact i.isLt
  have hvi := hstep (i.1 / g) (i.1 % g) (Nat.mod_lt _ hg) hlt
  have hi_eq : (⟨i.1 / g * g + i.1 % g, hlt⟩ : Fin n) = i := by ext; exact hdivmod
  rw [hi_eq] at hvi; rw [hvi]; congr 1
  dsimp only [b, boolToSign]
  rcases hv ⟨i.1 % g, lt_of_lt_of_le (Nat.mod_lt _ hg) hgle⟩ with h | h <;> simp [h]

/-- Exact `Fin g → Bool` parameterization of `{v ∈ V₀^{±} | ρ^[g] v = -v}`. -/
theorem filter_cyclicShift_iterate_eq_neg {n g : ℕ} (hn : 0 < n) (hgn : 2 * g ∣ n) :
    (middleLayerPmInt n).filter (fun v ↦ cyclicShift^[g] v = -v) =
      (Finset.univ : Finset (Fin g → Bool)).map
        ⟨expandHalfPeriod n g, expandHalfPeriod_injective hn hgn⟩ := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨hvpm, hneg⟩ ↦ exists_expandHalfPeriod_of_cyclicShift_iterate_eq_neg hn hgn
      (mem_middleLayerPmInt_iff.mp hvpm).1 hneg,
    fun ⟨b, hb⟩ ↦ hb ▸ ⟨expandHalfPeriod_mem_middleLayerPmInt hn hgn b,
      cyclicShift_iterate_expandHalfPeriod hn hgn b⟩⟩

/-- Extract the length-`g` Boolean prefix of `v : Fin n → ℤ`. -/
def extractHalfBits (n g : ℕ) (v : Fin n → ℤ) : Fin g → Bool :=
  fun j ↦ if h : j.1 < n then decide (v ⟨j.1, h⟩ = 1) else false

@[simp]
theorem extractHalfBits_expandHalfPeriod {n g : ℕ} (hn : 0 < n) (hgn : 2 * g ∣ n)
    (b : Fin g → Bool) : extractHalfBits n g (expandHalfPeriod n g b) = b := by
  have hg := pos_of_two_mul_dvd hn hgn
  have hgle : g ≤ n := by have := Nat.le_of_dvd hn hgn; omega
  ext j; have hj : j.1 < n := lt_of_lt_of_le j.isLt hgle
  simp only [extractHalfBits, dite_eq_left_iff.mpr (fun h ↦ absurd hj h),
    expandHalfPeriod_apply hg, Nat.div_eq_of_lt j.isLt, Nat.zero_mod, ↓reduceIte,
    Nat.mod_eq_of_lt j.isLt, one_mul, Fin.eta]
  cases b j <;> simp [boolToSign]

@[simp]
theorem extractHalfBits_neg {n g : ℕ} (hgn : g ≤ n) {v : Fin n → ℤ}
    (hv : ∀ i, v i = 1 ∨ v i = -1) :
    extractHalfBits n g (-v) = fun j ↦ !(extractHalfBits n g v j) := by
  ext j; have hj : j.1 < n := lt_of_lt_of_le j.isLt hgn
  simp only [extractHalfBits, hj, ↓reduceDIte, Pi.neg_apply]
  rcases hv ⟨j.1, hj⟩ with h1 | hm1
  · simp [h1]
  · simp [hm1]

private lemma odd_div_imp_cyclicShift_neg {n d g : ℕ} {v : Fin n → ℤ}
    (hdg : d ∣ g) (hodd : Odd (g / d)) (hd : cyclicShift^[d] v = -v) :
    cyclicShift^[g] v = -v := by
  rw [(Nat.div_mul_cancel hdg).symm]; exact cyclicShift_iterate_eq_neg_mul_odd hd hodd

private lemma even_div_disjoint_cyclicShift_neg {n d g : ℕ} (hn : 0 < n) {v : Fin n → ℤ}
    (hv : ∀ i, v i = 1 ∨ v i = -1) (hdg : 2 * d ∣ g) (hd : cyclicShift^[d] v = -v) :
    cyclicShift^[g] v ≠ -v := by
  rcases hdg with ⟨k, hk⟩
  have h2d : cyclicShift^[2 * d] v = v := cyclicShift_iterate_eq_self_mul_even hd (by decide)
  have hg : cyclicShift^[g] v = v := by
    rw [hk, mul_comm (2 * d) k]; exact cyclicShift_iterate_mul_of_eq h2d k
  rw [hg]; exact vec_ne_neg_of_pm_one hn hv

/-- For `n = 2 * g` with `Odd g` (`n ∈ {6, 10}`), `selfNegMiddleLayerInt n` is parameterized by
a single `Fin g → Bool`. -/
theorem selfNegMiddleLayerInt_eq_single {n g : ℕ} (hn : 0 < n) (hng : n = 2 * g) (hgodd : Odd g) :
    selfNegMiddleLayerInt n =
      (Finset.univ : Finset (Fin g → Bool)).map
        ⟨expandHalfPeriod n g, expandHalfPeriod_injective hn ⟨1, by omega⟩⟩ := by
  rw [← filter_cyclicShift_iterate_eq_neg hn ⟨1, by omega⟩, selfNegMiddleLayerInt_def]
  ext v; simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hvpm, hmem⟩
    obtain ⟨d, ⟨k, hk⟩, hd⟩ :=
      (neg_mem_cyclicOrbit_iff hn (mem_middleLayerPmInt_iff.mp hvpm).1).mp hmem
    have hdg : d ∣ g := ⟨k, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith)⟩
    have hd_pos : 0 < d := by
      by_contra hd0; obtain rfl : d = 0 := by omega
      exact vec_ne_neg_of_pm_one hn (mem_middleLayerPmInt_iff.mp hvpm).1 (by simpa using hd)
    rcases hdg with ⟨q, hq⟩
    have hodd_q : Odd (g / d) := by
      rw [hq, Nat.mul_div_cancel_left _ hd_pos]; rw [hq] at hgodd; exact (Nat.odd_mul.mp hgodd).2
    exact ⟨hvpm, odd_div_imp_cyclicShift_neg ⟨q, hq⟩ hodd_q hd⟩
  · rintro ⟨hvpm, hneg⟩
    exact ⟨hvpm, (neg_mem_cyclicOrbit_iff hn (mem_middleLayerPmInt_iff.mp hvpm).1).mpr
      ⟨g, ⟨1, by omega⟩, hneg⟩⟩

/-- Disjointness of two period families when `2 * g₂ ∣ g₁`. -/
theorem disjoint_expandHalfPeriod_map {n g₁ g₂ : ℕ} (hn : 0 < n) (hg₁n : 2 * g₁ ∣ n)
    (hg₂n : 2 * g₂ ∣ n) (hdiv : 2 * g₂ ∣ g₁) :
    Disjoint
      ((Finset.univ : Finset (Fin g₁ → Bool)).map
        ⟨expandHalfPeriod n g₁, expandHalfPeriod_injective hn hg₁n⟩)
      ((Finset.univ : Finset (Fin g₂ → Bool)).map
        ⟨expandHalfPeriod n g₂, expandHalfPeriod_injective hn hg₂n⟩) := by
  rw [← filter_cyclicShift_iterate_eq_neg hn hg₁n, ← filter_cyclicShift_iterate_eq_neg hn hg₂n,
    Finset.disjoint_left]
  intro v hv1 hv2; rw [Finset.mem_filter] at hv1 hv2
  exact even_div_disjoint_cyclicShift_neg hn (mem_middleLayerPmInt_iff.mp hv1.1).1 hdiv hv2.2 hv1.2

private lemma selfNegMiddleLayerInt_eq_double {n g₁ g₂ : ℕ} (hn : 0 < n)
    (hg₁ : 2 * g₁ ∣ n) (hg₂ : 2 * g₂ ∣ n)
    (hcov : ∀ d : ℕ, 2 * d ∣ n → 0 < d → (d ∣ g₁ ∧ Odd (g₁ / d)) ∨ (d ∣ g₂ ∧ Odd (g₂ / d))) :
    selfNegMiddleLayerInt n =
      (Finset.univ : Finset (Fin g₁ → Bool)).map
          ⟨expandHalfPeriod n g₁, expandHalfPeriod_injective hn hg₁⟩ ∪
        (Finset.univ : Finset (Fin g₂ → Bool)).map
          ⟨expandHalfPeriod n g₂, expandHalfPeriod_injective hn hg₂⟩ := by
  rw [← filter_cyclicShift_iterate_eq_neg hn hg₁, ← filter_cyclicShift_iterate_eq_neg hn hg₂,
    selfNegMiddleLayerInt_def]
  ext v; simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hvpm, hmem⟩
    obtain ⟨d, hdn, hd⟩ :=
      (neg_mem_cyclicOrbit_iff hn (mem_middleLayerPmInt_iff.mp hvpm).1).mp hmem
    have hd_pos : 0 < d := by
      by_contra hd0; obtain rfl : d = 0 := by omega
      exact vec_ne_neg_of_pm_one hn (mem_middleLayerPmInt_iff.mp hvpm).1 (by simpa using hd)
    rcases hcov d hdn hd_pos with ⟨hdg, hodd⟩ | ⟨hdg, hodd⟩
    · exact Or.inl ⟨hvpm, odd_div_imp_cyclicShift_neg hdg hodd hd⟩
    · exact Or.inr ⟨hvpm, odd_div_imp_cyclicShift_neg hdg hodd hd⟩
  · rintro (⟨hvpm, hneg⟩ | ⟨hvpm, hneg⟩)
    · exact ⟨hvpm, (neg_mem_cyclicOrbit_iff hn (mem_middleLayerPmInt_iff.mp hvpm).1).mpr
        ⟨g₁, hg₁, hneg⟩⟩
    · exact ⟨hvpm, (neg_mem_cyclicOrbit_iff hn (mem_middleLayerPmInt_iff.mp hvpm).1).mpr
        ⟨g₂, hg₂, hneg⟩⟩

private lemma selfNegMiddleLayerInt_eight :
    selfNegMiddleLayerInt 8 =
      (Finset.univ : Finset (Fin 4 → Bool)).map
          ⟨expandHalfPeriod 8 4, expandHalfPeriod_injective (by decide) (by decide)⟩ ∪
        ((Finset.univ : Finset (Fin 2 → Bool)).map
          ⟨expandHalfPeriod 8 2, expandHalfPeriod_injective (by decide) (by decide)⟩ ∪
        (Finset.univ : Finset (Fin 1 → Bool)).map
          ⟨expandHalfPeriod 8 1, expandHalfPeriod_injective (by decide) (by decide)⟩) := by
  have h4 := filter_cyclicShift_iterate_eq_neg (n := 8) (g := 4) (by decide) (by decide)
  have h2 := filter_cyclicShift_iterate_eq_neg (n := 8) (g := 2) (by decide) (by decide)
  have h1 := filter_cyclicShift_iterate_eq_neg (n := 8) (g := 1) (by decide) (by decide)
  rw [← h4, ← h2, ← h1, selfNegMiddleLayerInt_def]
  ext v; simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hvpm, hmem⟩
    obtain ⟨d, ⟨k, hk⟩, hd⟩ :=
      (neg_mem_cyclicOrbit_iff (n := 8) (by decide) (mem_middleLayerPmInt_iff.mp hvpm).1).mp hmem
    have hd_pos : 0 < d := by
      by_contra hd0; obtain rfl : d = 0 := by omega
      exact vec_ne_neg_of_pm_one (by decide) (mem_middleLayerPmInt_iff.mp hvpm).1
        (by simpa using hd)
    rcases k with _ | _ | _ | _ | _ | k
    · simp at hk
    · obtain rfl : d = 4 := by omega
      exact Or.inl ⟨hvpm, hd⟩
    · obtain rfl : d = 2 := by omega
      exact Or.inr (Or.inl ⟨hvpm, hd⟩)
    · exfalso; omega
    · obtain rfl : d = 1 := by omega
      exact Or.inr (Or.inr ⟨hvpm, hd⟩)
    · exfalso; nlinarith
  · rintro (⟨hvpm, hneg⟩ | ⟨hvpm, hneg⟩ | ⟨hvpm, hneg⟩)
    · exact ⟨hvpm, (neg_mem_cyclicOrbit_iff (n := 8) (by decide)
        (mem_middleLayerPmInt_iff.mp hvpm).1).mpr ⟨4, by decide, hneg⟩⟩
    · exact ⟨hvpm, (neg_mem_cyclicOrbit_iff (n := 8) (by decide)
        (mem_middleLayerPmInt_iff.mp hvpm).1).mpr ⟨2, by decide, hneg⟩⟩
    · exact ⟨hvpm, (neg_mem_cyclicOrbit_iff (n := 8) (by decide)
        (mem_middleLayerPmInt_iff.mp hvpm).1).mpr ⟨1, by decide, hneg⟩⟩

end SelfNegCharacterization

/-! ### Bitmask SAT tables and `decide` verification (`≤ 64` domain size) -/

section BitmaskTables

/-- Decode a natural number `< 2^g` (little-endian) into `Fin g → Bool`. -/
def bitsFromNat : (g : ℕ) → ℕ → Fin g → Bool
  | 0, _, _ => false
  | _ + 1, k, i => Fin.cases (k % 2 == 1) (fun j ↦ bitsFromNat _ (k / 2) j) i

/-- Encode `b : Fin g → Bool` (little-endian) as a natural number `< 2^g`. -/
def bitsToNat : {g : ℕ} → (Fin g → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, b => (if b 0 then 1 else 0) + 2 * bitsToNat (Fin.tail b)

private lemma bitsToNat_lt : {g : ℕ} → (b : Fin g → Bool) → bitsToNat b < 2 ^ g
  | 0, _ => by simp [bitsToNat]
  | g + 1, b => by
    have ih := bitsToNat_lt (Fin.tail b)
    simp only [bitsToNat, pow_succ']; split_ifs <;> omega

private lemma bitsFromNat_bitsToNat :
    {g : ℕ} → (b : Fin g → Bool) → bitsFromNat g (bitsToNat b) = b
  | 0, _ => funext fun i ↦ Fin.elim0 i
  | g + 1, b => by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [bitsFromNat, Fin.cases_zero, bitsToNat]; cases b 0 <;> simp
    · simp only [bitsFromNat, Fin.cases_succ, bitsToNat]
      have hdiv : ((if b 0 then 1 else 0) + 2 * bitsToNat (Fin.tail b)) / 2 =
          bitsToNat (Fin.tail b) := by cases b 0 <;> simp; omega
      rw [hdiv, bitsFromNat_bitsToNat (Fin.tail b)]; rfl

private lemma bitsToNat_bitsFromNat :
    {g k : ℕ} → k < 2 ^ g → bitsToNat (bitsFromNat g k) = k
  | 0, k, hk => by simp only [pow_zero] at hk; simp [bitsToNat]; omega
  | g + 1, k, hk => by
    have hk2 : k / 2 < 2 ^ g := by rw [pow_succ'] at hk; omega
    have ih := bitsToNat_bitsFromNat hk2
    have h0 : bitsFromNat (g + 1) k 0 = (k % 2 == 1) := by simp [bitsFromNat]
    have htail : Fin.tail (bitsFromNat (g + 1) k) = bitsFromNat g (k / 2) := by
      ext j; simp [Fin.tail, bitsFromNat]
    simp only [bitsToNat, h0, htail, ih]
    by_cases hmod : k % 2 = 1 <;> simp [hmod] <;> omega

private lemma bitsToNat_not :
    {g : ℕ} → (b : Fin g → Bool) → bitsToNat (fun j ↦ !b j) = 2 ^ g - 1 - bitsToNat b
  | 0, _ => by simp [bitsToNat]
  | g + 1, b => by
    have ih := bitsToNat_not (Fin.tail b)
    have hlt := bitsToNat_lt (Fin.tail b)
    have htail : Fin.tail (fun j ↦ !b j) = fun j ↦ !(Fin.tail b j) := rfl
    simp only [bitsToNat, htail, ih, pow_succ']
    by_cases h0 : b 0 <;> simp [h0] <;> omega

/-- Equivalence `Fin (2^g) ≃ (Fin g → Bool)`. -/
def bitsEquiv (g : ℕ) : Fin (2 ^ g) ≃ (Fin g → Bool) where
  toFun k := bitsFromNat g k.1
  invFun b := ⟨bitsToNat b, bitsToNat_lt b⟩
  left_inv k := Fin.ext (bitsToNat_bitsFromNat k.isLt)
  right_inv b := bitsFromNat_bitsToNat b

/-- `{±1}`-sign lookup from a `ℕ` bitmask on `Fin g → Bool`. -/
def maskSign (g mask : ℕ) (b : Fin g → Bool) : ℤ :=
  if Nat.testBit mask (bitsToNat b) then 1 else -1

/-- Every `maskSign` value lies in `{1, -1}`. -/
theorem maskSign_eq_one_or_neg_one (g mask : ℕ) (b : Fin g → Bool) :
    maskSign g mask b = 1 ∨ maskSign g mask b = -1 := by
  dsimp only [maskSign]; split_ifs <;> simp

/-- Bitmask antisymmetry on `Finset.range (2^g)` implies
`maskSign g mask (!b) = -maskSign g mask b`. -/
theorem maskSign_not_eq_neg {g mask : ℕ}
    (hanti : ∀ k ∈ Finset.range (2 ^ g), Nat.testBit mask (2 ^ g - 1 - k) = !Nat.testBit mask k)
    (b : Fin g → Bool) : maskSign g mask (fun j ↦ !b j) = -maskSign g mask b := by
  have hk := hanti (bitsToNat b) (Finset.mem_range.mpr (bitsToNat_lt b))
  simp only [maskSign, bitsToNat_not, hk]
  cases Nat.testBit mask (bitsToNat b) <;> simp

/-- Coordinatewise `Finset.range (2^g)` expansion of
`∑ b, maskSign g mask b • expandHalfPeriod n g b`. -/
theorem sum_maskSign_smul_expandHalfPeriod_apply (n g mask : ℕ) (i : Fin n) :
    (∑ b : Fin g → Bool, maskSign g mask b • expandHalfPeriod n g b) i =
      ∑ k ∈ Finset.range (2 ^ g),
        (if Nat.testBit mask k then (1 : ℤ) else -1) *
          expandHalfPeriod n g (bitsFromNat g k) i := by
  rw [Finset.sum_apply, ← Equiv.sum_comp (bitsEquiv g)
    (fun b ↦ (maskSign g mask b • expandHalfPeriod n g b) i)]
  have heq : (∑ k : Fin (2 ^ g),
      (maskSign g mask (bitsEquiv g k) • expandHalfPeriod n g (bitsEquiv g k)) i) =
      ∑ k : Fin (2 ^ g), (maskSign g mask (bitsFromNat g k.1) •
        expandHalfPeriod n g (bitsFromNat g k.1)) i := rfl
  rw [heq, Fin.sum_univ_eq_sum_range (fun k ↦ (maskSign g mask (bitsFromNat g k) •
    expandHalfPeriod n g (bitsFromNat g k)) i)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt : k < 2 ^ g := Finset.mem_range.mp hk
  simp [maskSign, bitsToNat_bitsFromNat hklt]

private lemma single_mask_witness {n g mask : ℕ} (hn : 0 < n) (hng : n = 2 * g) (hgodd : Odd g)
    (hanti : ∀ k ∈ Finset.range (2 ^ g), Nat.testBit mask (2 ^ g - 1 - k) = !Nat.testBit mask k)
    (hsum : ∀ i : Fin n, (∑ k ∈ Finset.range (2 ^ g),
      (if Nat.testBit mask k then (1 : ℤ) else -1) *
        expandHalfPeriod n g (bitsFromNat g k) i) = 0) :
    ∃ ε : (Fin n → ℝ) → ℝ,
      (∀ v ∈ middleLayerVectors n, ε v = 1 ∨ ε v = -1) ∧
        ∑ v ∈ middleLayerVectors n, ε v • v = 0 := by
  let τ : (Fin n → ℤ) → ℤ := fun v ↦ maskSign g mask (extractHalfBits n g v)
  obtain ⟨ε, hε1, hεsum⟩ := exists_sign_sum_middleLayerVectors_of_selfNeg hn 0 τ
    (fun v _ ↦ maskSign_eq_one_or_neg_one g mask _)
    (fun v hv ↦ by
      dsimp only [τ]
      rw [extractHalfBits_neg (by omega)
        (mem_middleLayerPmInt_iff.mp (mem_selfNegMiddleLayerInt_iff.mp hv).1).1]
      exact maskSign_not_eq_neg hanti _)
    (by
      rw [selfNegMiddleLayerInt_eq_single hn hng hgodd, Finset.sum_map]
      ext i; simp only [Function.Embedding.coeFn_mk]
      have hcongr : (∑ b : Fin g → Bool, τ (expandHalfPeriod n g b) • expandHalfPeriod n g b) =
          ∑ b : Fin g → Bool, maskSign g mask b • expandHalfPeriod n g b :=
        Finset.sum_congr rfl fun b _ ↦ by
          simp [τ, extractHalfBits_expandHalfPeriod hn ⟨1, by omega⟩ b]
      rw [hcongr, sum_maskSign_smul_expandHalfPeriod_apply, hsum i]; simp)
  exact ⟨ε, hε1, by rw [hεsum]; ext; simp⟩

private lemma double_mask_witness {n g₁ g₂ m₁ m₂ : ℕ} (hn : 0 < n) (hg₁ : 2 * g₁ ∣ n)
    (hg₂ : 2 * g₂ ∣ n) (hdiv : 2 * g₂ ∣ g₁)
    (hpart : selfNegMiddleLayerInt n =
      (Finset.univ : Finset (Fin g₁ → Bool)).map
          ⟨expandHalfPeriod n g₁, expandHalfPeriod_injective hn hg₁⟩ ∪
        (Finset.univ : Finset (Fin g₂ → Bool)).map
          ⟨expandHalfPeriod n g₂, expandHalfPeriod_injective hn hg₂⟩)
    (hanti₁ : ∀ k ∈ Finset.range (2 ^ g₁), Nat.testBit m₁ (2 ^ g₁ - 1 - k) = !Nat.testBit m₁ k)
    (hanti₂ : ∀ k ∈ Finset.range (2 ^ g₂), Nat.testBit m₂ (2 ^ g₂ - 1 - k) = !Nat.testBit m₂ k)
    (w : Fin n → ℤ)
    (hsum : ∀ i : Fin n,
      (∑ k ∈ Finset.range (2 ^ g₁),
        (if Nat.testBit m₁ k then (1 : ℤ) else -1) *
          expandHalfPeriod n g₁ (bitsFromNat g₁ k) i) +
      (∑ k ∈ Finset.range (2 ^ g₂),
        (if Nat.testBit m₂ k then (1 : ℤ) else -1) *
          expandHalfPeriod n g₂ (bitsFromNat g₂ k) i) = 2 * w i) :
    ∃ (τ : (Fin n → ℤ) → ℤ),
      (∀ v ∈ selfNegMiddleLayerInt n, τ v = 1 ∨ τ v = -1) ∧
      (∀ v ∈ selfNegMiddleLayerInt n, τ (-v) = -τ v) ∧
      ∑ v ∈ selfNegMiddleLayerInt n, τ v • v = 2 • w := by
  have hg₁le : g₁ ≤ n := by have := Nat.le_of_dvd hn hg₁; omega
  have hg₂le : g₂ ≤ n := by have := Nat.le_of_dvd hn hg₂; omega
  let τ : (Fin n → ℤ) → ℤ := fun v ↦
    if cyclicShift^[g₁] v = -v
    then maskSign g₁ m₁ (extractHalfBits n g₁ v)
    else maskSign g₂ m₂ (extractHalfBits n g₂ v)
  refine ⟨τ, fun v _ ↦ by dsimp only [τ]; split_ifs <;> exact maskSign_eq_one_or_neg_one _ _ _,
    ?_, ?_⟩
  · intro v hv
    have hv1 := (mem_middleLayerPmInt_iff.mp (mem_selfNegMiddleLayerInt_iff.mp hv).1).1
    dsimp only [τ]
    have hsh : cyclicShift^[g₁] (-v) = -(-v) ↔ cyclicShift^[g₁] v = -v := by
      rw [cyclicShift_iterate_neg, neg_inj]
    simp only [hsh, extractHalfBits_neg hg₁le hv1, extractHalfBits_neg hg₂le hv1]
    split_ifs
    · exact maskSign_not_eq_neg hanti₁ _
    · exact maskSign_not_eq_neg hanti₂ _
  · rw [hpart, Finset.sum_union (disjoint_expandHalfPeriod_map hn hg₁ hg₂ hdiv),
      Finset.sum_map, Finset.sum_map]
    ext i; simp only [Function.Embedding.coeFn_mk]
    have hs1 : (∑ b : Fin g₁ → Bool, τ (expandHalfPeriod n g₁ b) • expandHalfPeriod n g₁ b) =
        ∑ b : Fin g₁ → Bool, maskSign g₁ m₁ b • expandHalfPeriod n g₁ b :=
      Finset.sum_congr rfl fun b _ ↦ by
        have hc := cyclicShift_iterate_expandHalfPeriod hn hg₁ b
        dsimp only [τ]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), extractHalfBits_expandHalfPeriod hn hg₁ b]
    have hs2 : (∑ b : Fin g₂ → Bool, τ (expandHalfPeriod n g₂ b) • expandHalfPeriod n g₂ b) =
        ∑ b : Fin g₂ → Bool, maskSign g₂ m₂ b • expandHalfPeriod n g₂ b :=
      Finset.sum_congr rfl fun b _ ↦ by
        have hnc := even_div_disjoint_cyclicShift_neg hn
          (expandHalfPeriod_pm_one (pos_of_two_mul_dvd hn hg₂) b) hdiv
          (cyclicShift_iterate_expandHalfPeriod hn hg₂ b)
        dsimp only [τ]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnc), extractHalfBits_expandHalfPeriod hn hg₂ b]
    rw [Pi.add_apply, hs1, hs2, sum_maskSign_smul_expandHalfPeriod_apply,
      sum_maskSign_smul_expandHalfPeriod_apply, hsum i]; simp

/-- **Lemma `lem:nevensmall` (`main.tex:592-594`)**: for `n ∈ {6, 10, 12}`, there exist signs
`ε_v ∈ {-1, 1}` for each `v ∈ middleLayerVectors n` such that `∑_{v ∈ V₀} ε_v • v = 0`. -/
theorem lem_nevensmall {n : ℕ} (hn : n ∈ ({6, 10, 12} : Set ℕ)) :
    ∃ ε : (Fin n → ℝ) → ℝ,
      (∀ v ∈ middleLayerVectors n, ε v = 1 ∨ ε v = -1) ∧
        ∑ v ∈ middleLayerVectors n, ε v • v = 0 := by
  rcases hn with rfl | rfl | rfl
  · exact single_mask_witness (n := 6) (g := 3) (mask := 0x69)
      (by decide) rfl (by decide) (by decide) (fun i ↦ by fin_cases i <;> decide)
  · exact single_mask_witness (n := 10) (g := 5) (mask := 0x366cc993)
      (by decide) rfl (by decide) (by decide) (fun i ↦ by fin_cases i <;> decide)
  · have hcov : ∀ d : ℕ, 2 * d ∣ 12 → 0 < d →
        (d ∣ 6 ∧ Odd (6 / d)) ∨ (d ∣ 3 ∧ Odd (3 / d)) := by
      intro d ⟨k, hk⟩ hd
      rcases k with _ | _ | _ | _ | _ | _ | _ | k
      · simp at hk
      · left
        obtain rfl : d = 6 := by omega
        decide
      · right
        obtain rfl : d = 3 := by omega
        decide
      · left
        obtain rfl : d = 2 := by omega
        decide
      · omega
      · omega
      · right
        obtain rfl : d = 1 := by omega
        decide
      · exfalso; nlinarith
    obtain ⟨τ, hτ1, hτanti, hτsum⟩ := double_mask_witness (n := 12) (g₁ := 6) (g₂ := 3)
      (m₁ := 0x3d91c2ad4abc7643) (m₂ := 0x69) (by decide) (by decide) (by decide) (by decide)
      (selfNegMiddleLayerInt_eq_double (by decide) (by decide) (by decide) hcov)
      (by decide) (by decide) 0 (fun i ↦ by fin_cases i <;> decide)
    obtain ⟨ε, hε1, hεsum⟩ := exists_sign_sum_middleLayerVectors_of_selfNeg (by decide) 0 τ
      hτ1 hτanti hτsum
    exact ⟨ε, hε1, by rw [hεsum]; ext; simp⟩

/-- For `n = 2`, the middle layer `middleLayerVectors 2` is the singleton `{![1, -1]}`. -/
theorem middleLayerVectors_two :
    middleLayerVectors 2 = ({![1, -1]} : Finset (Fin 2 → ℝ)) := by
  ext v
  simp only [mem_middleLayerVectors_iff, Finset.mem_singleton, Fin.forall_fin_two,
    Fin.sum_univ_two]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨_, h0⟩, hsum⟩
    have hv0 : v 0 = 1 := h0
    ext i; fin_cases i
    · exact hv0
    · change v 1 = -1; linarith
  · rintro rfl; refine ⟨⟨Or.inl rfl, Or.inr rfl⟩, ⟨by decide, rfl⟩, by norm_num⟩

/-- For `n = 2`, choosing `ε = -1` on `middleLayerVectors 2` gives `∑ v, ε v • v = -![1, -1]`. -/
theorem exists_sign_sum_middleLayerVectors_two_neg :
    ∃ ε : (Fin 2 → ℝ) → ℝ,
      (∀ v ∈ middleLayerVectors 2, ε v = 1 ∨ ε v = -1) ∧
        ∑ v ∈ middleLayerVectors 2, ε v • v = -fun i ↦ ((![1, -1] : Fin 2 → ℤ) i : ℝ) := by
  refine ⟨fun _ ↦ -1, fun _ _ ↦ Or.inr rfl, ?_⟩
  rw [middleLayerVectors_two, Finset.sum_singleton, neg_one_smul]
  ext i; fin_cases i <;> simp

private lemma four_selfNeg_witness :
    ∃ (τ : (Fin 4 → ℤ) → ℤ),
      (∀ v ∈ selfNegMiddleLayerInt 4, τ v = 1 ∨ τ v = -1) ∧
      (∀ v ∈ selfNegMiddleLayerInt 4, τ (-v) = -τ v) ∧
      ∑ v ∈ selfNegMiddleLayerInt 4, τ v • v = 2 • ![3, -1, -1, -1] := by
  have hcov : ∀ d : ℕ, 2 * d ∣ 4 → 0 < d →
      (d ∣ 2 ∧ Odd (2 / d)) ∨ (d ∣ 1 ∧ Odd (1 / d)) := by
    intro d ⟨k, hk⟩ hd
    rcases k with _ | _ | _ | k
    · simp at hk
    · left
      obtain rfl : d = 2 := by omega
      decide
    · right
      obtain rfl : d = 1 := by omega
      decide
    · exfalso; nlinarith
  exact double_mask_witness (n := 4) (g₁ := 2) (g₂ := 1) (m₁ := 0xa) (m₂ := 0x2)
    (by decide) (by decide) (by decide) (by decide)
    (selfNegMiddleLayerInt_eq_double (by decide) (by decide) (by decide) hcov)
    (by decide) (by decide) ![3, -1, -1, -1] (fun i ↦ by fin_cases i <;> decide)

private lemma eight_selfNeg_witness :
    ∃ (τ : (Fin 8 → ℤ) → ℤ),
      (∀ v ∈ selfNegMiddleLayerInt 8, τ v = 1 ∨ τ v = -1) ∧
      (∀ v ∈ selfNegMiddleLayerInt 8, τ (-v) = -τ v) ∧
      ∑ v ∈ selfNegMiddleLayerInt 8, τ v • v = 2 • ![3, -1, -1, -1, 3, -1, -1, -1] := by
  let mask4 : ℕ := 0xa55a; let mask2 : ℕ := 0xa; let mask1 : ℕ := 0x2
  let τ : (Fin 8 → ℤ) → ℤ := fun v ↦
    if cyclicShift^[4] v = -v then maskSign 4 mask4 (extractHalfBits 8 4 v)
    else if cyclicShift^[2] v = -v then maskSign 2 mask2 (extractHalfBits 8 2 v)
    else maskSign 1 mask1 (extractHalfBits 8 1 v)
  have hanti4 : ∀ k ∈ Finset.range (2 ^ 4),
      Nat.testBit mask4 (2 ^ 4 - 1 - k) = !Nat.testBit mask4 k := by decide
  have hanti2 : ∀ k ∈ Finset.range (2 ^ 2),
      Nat.testBit mask2 (2 ^ 2 - 1 - k) = !Nat.testBit mask2 k := by decide
  have hanti1 : ∀ k ∈ Finset.range (2 ^ 1),
      Nat.testBit mask1 (2 ^ 1 - 1 - k) = !Nat.testBit mask1 k := by decide
  have hsum8 : ∀ i : Fin 8,
      (∑ k ∈ Finset.range (2 ^ 4),
        (if Nat.testBit mask4 k then (1 : ℤ) else -1) *
          expandHalfPeriod 8 4 (bitsFromNat 4 k) i) +
      ((∑ k ∈ Finset.range (2 ^ 2),
        (if Nat.testBit mask2 k then (1 : ℤ) else -1) *
          expandHalfPeriod 8 2 (bitsFromNat 2 k) i) +
      (∑ k ∈ Finset.range (2 ^ 1),
        (if Nat.testBit mask1 k then (1 : ℤ) else -1) *
          expandHalfPeriod 8 1 (bitsFromNat 1 k) i)) =
        2 * (![3, -1, -1, -1, 3, -1, -1, -1] : Fin 8 → ℤ) i := fun i ↦ by fin_cases i <;> decide
  refine ⟨τ, fun v _ ↦ by dsimp only [τ]; split_ifs <;> exact maskSign_eq_one_or_neg_one _ _ _,
    ?_, ?_⟩
  · intro v hv
    have hv1 := (mem_middleLayerPmInt_iff.mp (mem_selfNegMiddleLayerInt_iff.mp hv).1).1
    dsimp only [τ]
    have hsh4 : cyclicShift^[4] (-v) = -(-v) ↔ cyclicShift^[4] v = -v := by
      rw [cyclicShift_iterate_neg, neg_inj]
    have hsh2 : cyclicShift^[2] (-v) = -(-v) ↔ cyclicShift^[2] v = -v := by
      rw [cyclicShift_iterate_neg, neg_inj]
    simp only [hsh4, hsh2, extractHalfBits_neg (by decide : 4 ≤ 8) hv1,
      extractHalfBits_neg (by decide : 2 ≤ 8) hv1, extractHalfBits_neg (by decide : 1 ≤ 8) hv1]
    split_ifs
    · exact maskSign_not_eq_neg hanti4 _
    · exact maskSign_not_eq_neg hanti2 _
    · exact maskSign_not_eq_neg hanti1 _
  · have hdisj21 := disjoint_expandHalfPeriod_map (n := 8) (g₁ := 2) (g₂ := 1)
      (by decide) (by decide) (by decide) (by decide)
    have hdisj42 := disjoint_expandHalfPeriod_map (n := 8) (g₁ := 4) (g₂ := 2)
      (by decide) (by decide) (by decide) (by decide)
    have hdisj41 := disjoint_expandHalfPeriod_map (n := 8) (g₁ := 4) (g₂ := 1)
      (by decide) (by decide) (by decide) (by decide)
    rw [selfNegMiddleLayerInt_eight,
      Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj42, hdisj41⟩),
      Finset.sum_union hdisj21, Finset.sum_map, Finset.sum_map, Finset.sum_map]
    ext i; simp only [Function.Embedding.coeFn_mk]
    have hs4 : (∑ b : Fin 4 → Bool, τ (expandHalfPeriod 8 4 b) • expandHalfPeriod 8 4 b) =
        ∑ b : Fin 4 → Bool, maskSign 4 mask4 b • expandHalfPeriod 8 4 b :=
      Finset.sum_congr rfl fun b _ ↦ by
        have hc := cyclicShift_iterate_expandHalfPeriod (n := 8) (g := 4) (by decide) (by decide) b
        dsimp only [τ]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h),
          extractHalfBits_expandHalfPeriod (by decide) (by decide) b]
    have hs2 : (∑ b : Fin 2 → Bool, τ (expandHalfPeriod 8 2 b) • expandHalfPeriod 8 2 b) =
        ∑ b : Fin 2 → Bool, maskSign 2 mask2 b • expandHalfPeriod 8 2 b :=
      Finset.sum_congr rfl fun b _ ↦ by
        have hc2 := cyclicShift_iterate_expandHalfPeriod (n := 8) (g := 2) (by decide) (by decide) b
        have hnc4 := even_div_disjoint_cyclicShift_neg (n := 8) (g := 4) (by decide)
          (expandHalfPeriod_pm_one (by decide) b) (by decide) hc2
        dsimp only [τ]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnc4),
          ite_eq_left_iff.mpr (fun h ↦ absurd hc2 h),
          extractHalfBits_expandHalfPeriod (by decide) (by decide) b]
    have hs1 : (∑ b : Fin 1 → Bool, τ (expandHalfPeriod 8 1 b) • expandHalfPeriod 8 1 b) =
        ∑ b : Fin 1 → Bool, maskSign 1 mask1 b • expandHalfPeriod 8 1 b :=
      Finset.sum_congr rfl fun b _ ↦ by
        have hc1 := cyclicShift_iterate_expandHalfPeriod (n := 8) (g := 1) (by decide) (by decide) b
        have hnc4 := even_div_disjoint_cyclicShift_neg (n := 8) (g := 4) (by decide)
          (expandHalfPeriod_pm_one (by decide) b) (by decide) hc1
        have hnc2 := even_div_disjoint_cyclicShift_neg (n := 8) (g := 2) (by decide)
          (expandHalfPeriod_pm_one (by decide) b) (by decide) hc1
        dsimp only [τ]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnc4),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnc2),
          extractHalfBits_expandHalfPeriod (by decide) (by decide) b]
    rw [Pi.add_apply, Pi.add_apply, hs4, hs2, hs1, sum_maskSign_smul_expandHalfPeriod_apply,
      sum_maskSign_smul_expandHalfPeriod_apply, sum_maskSign_smul_expandHalfPeriod_apply, hsum8 i]
    simp

/-- **Lemma `lem:npow2small` (`main.tex:799-801`)**: for `n ∈ {2, 4, 8}`, there exist signs
`ε_v ∈ {-1, 1}` for each `v ∈ middleLayerVectors n` and `w : Fin n → ℤ` with `∀ i, -1 ≤ w i`
such that `∑_{v ∈ V₀} ε_v • v = w`. -/
theorem lem_npow2small {n : ℕ} (hn : n ∈ ({2, 4, 8} : Set ℕ)) :
    ∃ ε : (Fin n → ℝ) → ℝ, ∃ w : Fin n → ℤ,
      (∀ v ∈ middleLayerVectors n, ε v = 1 ∨ ε v = -1) ∧
        (∀ i, -1 ≤ w i) ∧
        ∑ v ∈ middleLayerVectors n, ε v • v = fun i ↦ (w i : ℝ) := by
  rcases hn with rfl | rfl | rfl
  · refine ⟨fun _ ↦ 1, ![1, -1], fun _ _ ↦ Or.inl rfl, fun i ↦ by fin_cases i <;> decide, ?_⟩
    rw [middleLayerVectors_two, Finset.sum_singleton, one_smul]
    ext i; fin_cases i <;> simp
  · obtain ⟨τ, hτ1, hτanti, hτsum⟩ := four_selfNeg_witness
    obtain ⟨ε, hε1, hεsum⟩ :=
      exists_sign_sum_middleLayerVectors_of_selfNeg (by decide) ![3, -1, -1, -1] τ hτ1 hτanti hτsum
    exact ⟨ε, ![3, -1, -1, -1], hε1, fun i ↦ by fin_cases i <;> decide, hεsum⟩
  · obtain ⟨τ, hτ1, hτanti, hτsum⟩ := eight_selfNeg_witness
    obtain ⟨ε, hε1, hεsum⟩ := exists_sign_sum_middleLayerVectors_of_selfNeg (by decide)
      ![3, -1, -1, -1, 3, -1, -1, -1] τ hτ1 hτanti hτsum
    exact ⟨ε, ![3, -1, -1, -1, 3, -1, -1, -1], hε1, fun i ↦ by fin_cases i <;> decide, hεsum⟩

/-- The `lem:nevencenter(2)` / `lem:npow2` offset vector `w : Fin n → ℤ` defined by `w i = 1`
if `(i + 1) % 4 ≠ 0` and `-3` if `(i + 1) % 4 = 0`. -/
def npow2Offset (n : ℕ) : Fin n → ℤ := fun i ↦ if (i.1 + 1) % 4 ≠ 0 then 1 else -3

/-- Definitional unfolding of `npow2Offset`. -/
theorem npow2Offset_def (n : ℕ) :
    npow2Offset n = fun i ↦ if (i.1 + 1) % 4 ≠ 0 then 1 else -3 := by rfl

/-- Coordinatewise evaluation of `npow2Offset`. -/
@[simp, grind =]
theorem npow2Offset_apply (n : ℕ) (i : Fin n) :
    npow2Offset n i = if (i.1 + 1) % 4 ≠ 0 then 1 else -3 := by rfl

/-- Every coordinate of `npow2Offset n` is at most `1`. -/
theorem npow2Offset_le_one (n : ℕ) (i : Fin n) : npow2Offset n i ≤ 1 := by
  rw [npow2Offset_apply]; split_ifs <;> omega

/-- Cyclic-shift corollary of `lem:npow2small`: for `n ∈ {4, 8}`, shifting the `V₀^{±}` signing by
`ρ⁻¹` realizes `-npow2Offset n` as a signed sum over `middleLayerVectors n`. -/
theorem exists_sign_sum_middleLayerVectors_eq_neg_npow2Offset {n : ℕ}
    (hn : n ∈ ({4, 8} : Set ℕ)) :
    ∃ ε : (Fin n → ℝ) → ℝ,
      (∀ v ∈ middleLayerVectors n, ε v = 1 ∨ ε v = -1) ∧
        ∑ v ∈ middleLayerVectors n, ε v • v = -fun i ↦ (npow2Offset n i : ℝ) := by
  rcases hn with rfl | rfl
  · obtain ⟨τ, hτ1, hτanti, hτsum⟩ := four_selfNeg_witness
    have hshift : cyclicShift ![3, -1, -1, -1] = -npow2Offset 4 := by decide
    obtain ⟨ε, hε1, hεsum⟩ := exists_sign_sum_middleLayerVectors_cyclicShift (n := 4)
      (by decide) ![3, -1, -1, -1] τ hτ1 hτanti hτsum
    exact ⟨ε, hε1, by rw [hεsum, hshift]; ext; simp⟩
  · obtain ⟨τ, hτ1, hτanti, hτsum⟩ := eight_selfNeg_witness
    have hshift : cyclicShift ![3, -1, -1, -1, 3, -1, -1, -1] = -npow2Offset 8 := by decide
    obtain ⟨ε, hε1, hεsum⟩ := exists_sign_sum_middleLayerVectors_cyclicShift (n := 8)
      (by decide) ![3, -1, -1, -1, 3, -1, -1, -1] τ hτ1 hτanti hτsum
    exact ⟨ε, hε1, by rw [hεsum, hshift]; ext; simp⟩

/-- Negated variant of `exists_sign_sum_middleLayerVectors_eq_neg_npow2Offset`: for `n ∈ {4, 8}`,
`npow2Offset n` is also a signed sum over `middleLayerVectors n`. -/
theorem exists_sign_sum_middleLayerVectors_eq_npow2Offset {n : ℕ}
    (hn : n ∈ ({4, 8} : Set ℕ)) :
    ∃ ε : (Fin n → ℝ) → ℝ,
      (∀ v ∈ middleLayerVectors n, ε v = 1 ∨ ε v = -1) ∧
        ∑ v ∈ middleLayerVectors n, ε v • v = fun i ↦ (npow2Offset n i : ℝ) := by
  obtain ⟨ε, hε1, hεsum⟩ := exists_sign_sum_middleLayerVectors_eq_neg_npow2Offset hn
  refine ⟨fun v ↦ -ε v, fun v hv ↦ ?_, ?_⟩
  · rcases hε1 v hv with h1 | hm1
    · exact Or.inr (by simp [h1])
    · exact Or.inl (by simp [hm1])
  · simp only [neg_smul, Finset.sum_neg_distrib, hεsum, neg_neg]

/-- Small-case `lem:nevencenter(2)` witness (`n ∈ {4, 8}`):
`gravityCenter (middleLayerVectors n) - (1 / 2) • npow2Offset n` lies in
`Convex.subsetSums (middleLayerVectors n) id`. -/
theorem gravityCenter_sub_half_npow2Offset_mem_subsetSums {n : ℕ}
    (hn : n ∈ ({4, 8} : Set ℕ)) :
    gravityCenter (middleLayerVectors n) - (1 / 2 : ℝ) • (fun i ↦ (npow2Offset n i : ℝ)) ∈
      Convex.subsetSums (middleLayerVectors n) id := by
  obtain ⟨ε, hε1, hεsum⟩ := exists_sign_sum_middleLayerVectors_eq_neg_npow2Offset hn
  have hmem : -((1 / 2 : ℝ) • (fun i ↦ (npow2Offset n i : ℝ))) ∈
      (-gravityCenter (middleLayerVectors n)) +ᵥ Convex.subsetSums (middleLayerVectors n) id := by
    rw [mem_neg_gravityCenter_vadd_subsetSums_iff]
    refine ⟨ε, hε1, ?_⟩
    rw [hεsum, smul_neg]
  obtain ⟨x, hx, hxq⟩ := Set.mem_vadd_set.mp hmem
  have hx' : x = gravityCenter (middleLayerVectors n) -
      (1 / 2 : ℝ) • (fun i ↦ (npow2Offset n i : ℝ)) := by
    rw [vadd_eq_add, neg_add_eq_sub] at hxq
    exact eq_add_of_sub_eq hxq |>.trans (by rw [sub_eq_add_neg, add_comm])
  rwa [← hx']

end BitmaskTables

end Papers.arxiv_2512_03273

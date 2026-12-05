module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Chandra, Mohit Tawarmalani,
   "Minimizing risk measures with applications in network traffic engineering", arXiv:2511.23175
   (v1), https://arxiv.org/abs/2511.23175. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Papers.arxiv_2511_23175.RltRelaxation

/-!
# RLT Exactness on Weight Simplices (Proposition 4) and Tightening (Proposition 5)

This module formalizes Propositions 4 and 5 from Section 3.2 of Chandra and Tawarmalani
(`arXiv:2511.23175v1`, `Manuscript.tex`, lines 2126–2248):

- **Proposition 4** (`\label{prop_RLT_exact}`): when $1 - \gamma < \min_i p_i$ (and $\gamma \le 1$),
  `weightPolytope p γ` is the closed interior of an `Affine.Simplex` in $\mathbb{R}^{\iota_n}$
  (`weightSimplex`, `weightPolytope_eq_closedInterior_weightSimplex`,
  `exists_simplex_weightPolytope`), and the first-level RLT relaxation is exact:
  `R* = ν*` (`rltStar_eq_nuStar_of_lt_min_prob`), proved elementarily for all
  $0 \le \alpha < \gamma \le 1$ under standard Lean axioms.
- **Proposition 5** (`\label{prop_improving_RLT}`): when $\alpha^* \le \alpha < \gamma \le 1$ for
  $\alpha^*$ from Algorithm 1, the tightened relaxation `(R_I)` (`tightenedRltFeasible`,
  `tightenedRltStar`) satisfies `feas(R_I) ⊆ feas(R)` (`tightenedRltFeasible_subset_rltFeasible`)
  and remains a valid underestimate `R* ≤ R_I* ≤ ν* = ν*_V` (`rltStar_le_tightenedRltStar`,
  `tightenedRltStar_le_nuStar`, `tightenedRltStar_sandwich_varStar`).

## Main declarations

* `Papers.«arxiv-2511.23175».weightSimplexVertex`, `weightSimplex`,
  `weightPolytope_eq_closedInterior_weightSimplex`, `exists_simplex_weightPolytope`:
  simplex geometry of `weightPolytope`.
* `Papers.«arxiv-2511.23175».nuStar_le_rltObj_of_lt_min_prob`,
  `Papers.«arxiv-2511.23175».rltStar_eq_nuStar_of_lt_min_prob`: Proposition 4 RLT exactness.
* `Papers.«arxiv-2511.23175».tightenedRltTableConstraints`, `tightenedRltFeasible`,
  `tightenedRltStar`, `tightenedRltFeasible_subset_rltFeasible`, `convex_tightenedRltFeasible`,
  `rltStar_le_tightenedRltStar`, `tightenedRltStar_le_nuStar`,
  `tightenedRltStar_sandwich_varStar`: tightened RLT `(R_I)` and Proposition 5.

## Source correspondence

* Proposition 4 (`\label{prop_RLT_exact}`, lines 2129–2147): `weightSimplex`,
  `weightPolytope_eq_closedInterior_weightSimplex`, `exists_simplex_weightPolytope`,
  `rltStar_eq_nuStar_of_lt_min_prob`.
* Proposition 5 (`\label{prop_improving_RLT}`, lines 2153–2247): `tightenedRltFeasible`,
  `tightenedRltStar`, `tightenedRltFeasible_subset_rltFeasible`, `rltStar_le_tightenedRltStar`,
  `tightenedRltStar_le_nuStar`, `tightenedRltStar_sandwich_varStar`.

## Formalization notes

None in this module.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Affine BigOperators

namespace Papers.arxiv_2511_23175

/-! ### Proposition 4: Simplex characterization of `W'` and exactness `R* = ν*` -/

section Proposition4SimplexExactness

variable {ιl ιk ιn : Type*}

/-- Vertex `((1 - γ) / p j) • Pi.single j (1 : ℝ)` of `weightPolytope p γ` when
`1 - γ < p j`. -/
noncomputable def weightSimplexVertex (p : ιn → ℝ) (γ : ℝ) [DecidableEq ιn] (j : ιn) : ιn → ℝ :=
  ((1 - γ) / p j) • (Pi.single j (1 : ℝ) : ιn → ℝ)

lemma weightSimplexVertex_apply (p : ιn → ℝ) (γ : ℝ) [DecidableEq ιn] (j i : ιn) :
    weightSimplexVertex p γ j i = if i = j then (1 - γ) / p j else 0 := by
  simp only [weightSimplexVertex, Pi.smul_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij]

lemma weightSimplexVertex_mem [Fintype ιn] [DecidableEq ιn] {p : ιn → ℝ}
    {γ : ℝ} (hγ1 : γ ≤ 1) (hmin : ∀ i, 1 - γ < p i) (j : ιn) :
    weightSimplexVertex p γ j ∈ weightPolytope p γ := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have hpj : 0 < p j := h1γ.trans_lt (hmin j)
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [weightSimplexVertex_apply]
    split_ifs
    · exact ⟨div_nonneg h1γ hpj.le, (div_le_one hpj).mpr (hmin _).le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · simp_rw [weightSimplexVertex_apply]
    calc ∑ i, (if i = j then (1 - γ) / p j else 0) * p i
        = ((1 - γ) / p j) * p j := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hi; simp [hi]
            · intro hj; exact False.elim (hj (Finset.mem_univ j))
      _ = 1 - γ := div_mul_cancel₀ _ hpj.ne'

/-- When `γ < 1` and `1 - γ < p i` for all `i`, given an enumeration `e : Fin (m + 1) ≃ ιn`,
the scaled coordinate vertices `weightSimplexVertex p γ (e k)` form an `m`-simplex in
`ιn → ℝ`. -/
noncomputable def weightSimplex [DecidableEq ιn] {p : ιn → ℝ}
    {γ : ℝ} (hγ_lt : γ < 1) (hmin : ∀ i, 1 - γ < p i) {m : ℕ} (e : Fin (m + 1) ≃ ιn) :
    Affine.Simplex ℝ (ιn → ℝ) m where
  points k := weightSimplexVertex p γ (e k)
  independent := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hsub k
    have hpt : (Finset.univ.weightedVSub (fun k ↦ weightSimplexVertex p γ (e k)) w) =
        ∑ j, w j • weightSimplexVertex p γ (e j) := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw 0]
      simp [Finset.weightedVSubOfPoint_apply]
    have heval := congrFun (hpt ▸ hsub) (e k)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      weightSimplexVertex_apply] at heval
    have hterm : ∀ j, w j * (if e k = e j then (1 - γ) / p (e j) else 0) =
        if j = k then w k * ((1 - γ) / p (e k)) else 0 := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : e k ≠ e j := e.injective.ne (Ne.symm hjk)
        simp [hjk, hne]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ] at heval
    simp only [↓reduceIte] at heval
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_lt
    have hpk : 0 < p (e k) := h1γ.trans (hmin (e k))
    exact (mul_eq_zero.mp heval).resolve_right (div_pos h1γ hpk).ne'

/-- When `γ < 1` and `1 - γ < p i` for all `i`, `weightPolytope p γ` equals
`(weightSimplex hγ_lt hmin e).closedInterior`. -/
theorem weightPolytope_eq_closedInterior_weightSimplex [Fintype ιn] [DecidableEq ιn]
    {p : ιn → ℝ} (hp : IsProbDist p) {γ : ℝ} (hγ_lt : γ < 1) (hmin : ∀ i, 1 - γ < p i)
    {m : ℕ} (e : Fin (m + 1) ≃ ιn) :
    weightPolytope p γ = (weightSimplex hγ_lt hmin e).closedInterior := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_lt
  ext w'
  constructor
  · intro hw'
    let lam : Fin (m + 1) → ℝ := fun k ↦ (p (e k) / (1 - γ)) * w' (e k)
    have hlam_sum : ∑ k, lam k = 1 := by
      calc ∑ k, lam k = (1 - γ)⁻¹ * ∑ k, w' (e k) * p (e k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp only [lam]; ring
        _ = (1 - γ)⁻¹ * ∑ i, w' i * p i := by
            congr 1; exact e.sum_comp fun i ↦ w' i * p i
        _ = 1 := by rw [hw'.2, inv_mul_cancel₀ h1γ.ne']
    have hcomb : Finset.univ.affineCombination ℝ (weightSimplex hγ_lt hmin e).points lam = w' := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hlam_sum]
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, weightSimplex,
        weightSimplexVertex_apply]
      have hterm : ∀ k, lam k * (if i = e k then (1 - γ) / p (e k) else 0) =
          if k = e.symm i then w' i else 0 := fun k ↦ by
        by_cases hk : k = e.symm i
        · subst hk
          have hpi : 0 < p i := h1γ.trans (hmin i)
          simp only [Equiv.apply_symm_apply, ↓reduceIte, lam]
          field_simp [h1γ.ne', hpi.ne']
        · have hne : i ≠ e k := fun heq ↦ hk (e.symm_apply_eq.mpr heq).symm
          simp [hk, hne]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
    rw [← hcomb, (weightSimplex hγ_lt hmin e).affineCombination_mem_closedInterior_iff hlam_sum]
    intro k
    have hpk : 0 < p (e k) := h1γ.trans (hmin (e k))
    have hle1 : lam k ≤ 1 := by
      have hsum_term : w' (e k) * p (e k) ≤ ∑ i, w' i * p i :=
        Finset.single_le_sum (fun i _ ↦ mul_nonneg (hw'.1 i).1 (hp.nonneg i))
          (Finset.mem_univ (e k))
      rw [hw'.2] at hsum_term
      dsimp only [lam]
      rw [mul_comm, ← mul_div_assoc, div_le_one h1γ]
      exact hsum_term
    exact ⟨mul_nonneg (div_nonneg hpk.le h1γ.le) (hw'.1 (e k)).1, hle1⟩
  · rintro ⟨lam, hlam_sum, hlam01, rfl⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hlam_sum]
    have hv : ∀ k, (weightSimplex hγ_lt hmin e).points k ∈ weightPolytope p γ := fun k ↦
      weightSimplexVertex_mem hγ_lt.le hmin (e k)
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hlo : 0 ≤ ∑ k, lam k * (weightSimplex hγ_lt hmin e).points k i :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam01 k).1 ((hv k).1 i).1
      have hhi : ∑ k, lam k * (weightSimplex hγ_lt hmin e).points k i ≤ 1 := by
        calc ∑ k, lam k * (weightSimplex hγ_lt hmin e).points k i
            ≤ ∑ k, lam k * 1 := Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_left ((hv k).1 i).2 (hlam01 k).1
          _ = 1 := by simp [hlam_sum]
      exact ⟨hlo, hhi⟩
    · calc ∑ i, (∑ k, lam k • (weightSimplex hγ_lt hmin e).points k) i * p i
          = ∑ k, lam k * ∑ i, (weightSimplex hγ_lt hmin e).points k i * p i := by
              simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
                Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ k, lam k * (1 - γ) := by
              refine Finset.sum_congr rfl fun k _ ↦ by rw [(hv k).2]
        _ = 1 - γ := by rw [← Finset.sum_mul, hlam_sum, one_mul]

/-- Whenever `1 - γ < p i` for all `i` and `γ ≤ 1`, `weightPolytope p γ` is the closed interior
of an `Affine.Simplex` in `ιn → ℝ` (an `(n - 1)`-simplex when `γ < 1`, and the `0`-simplex
`{0}` at `γ = 1`). -/
theorem exists_simplex_weightPolytope [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {γ : ℝ} (hγ1 : γ ≤ 1) (hmin : ∀ i, 1 - γ < p i) :
    ∃ m : ℕ, ∃ S : Affine.Simplex ℝ (ιn → ℝ) m, weightPolytope p γ = S.closedInterior := by
  classical
  rcases hγ1.eq_or_lt with rfl | hγ_lt
  · have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    let S₀ : Affine.Simplex ℝ (ιn → ℝ) 0 :=
      ⟨fun _ ↦ 0, affineIndependent_of_subsingleton _ _⟩
    refine ⟨0, S₀, ?_⟩
    ext w'
    constructor
    · intro hw'
      have hw0 : w' = 0 := by
        ext i
        have hsum0 : ∑ j, w' j * p j = 0 := by simpa using hw'.2
        have hmul0 : w' i * p i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
            mul_nonneg (hw'.1 j).1 (hp.nonneg j)).mp hsum0 i (Finset.mem_univ i)
        exact (mul_eq_zero.mp hmul0).resolve_right (by simpa using hmin i : 0 < p i).ne'
      have hlam_sum : ∑ _ : Fin 1, (1 : ℝ) = 1 := by simp
      have hcomb0 : Finset.univ.affineCombination ℝ S₀.points (fun _ ↦ (1 : ℝ)) = 0 := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hlam_sum]
        simp [S₀]
      rw [hw0, ← hcomb0, S₀.affineCombination_mem_closedInterior_iff hlam_sum]
      intro _
      exact ⟨zero_le_one, le_rfl⟩
    · rintro ⟨lam, hlam_sum, _, rfl⟩
      have h0 : Finset.univ.affineCombination ℝ S₀.points lam = 0 := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hlam_sum]
        simp [S₀]
      rw [h0]
      exact ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩
  · have : Nonempty ιn := hp.nonempty
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ιn))
    let e : Fin (m + 1) ≃ ιn := (Fintype.equivFinOfCardEq hm).symm
    exact ⟨m, weightSimplex hγ_lt hmin e,
      weightPolytope_eq_closedInterior_weightSimplex hp hγ_lt hmin e⟩

private lemma jointPolytope_const_line [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c))
    (dx : ιk → ℝ) (S : ℝ)
    (hAB : ∀ r, ∑ l, A r l * dx l + ∑ i, B r i * S = 0) : S = 0 := by
  by_contra hSne
  obtain ⟨⟨x₀, T₀⟩, hz₀⟩ := hXT_ne
  let t : ℝ := (nuStar p α γ (jointPolytope A B c) - 1 - discRangeExp p α γ T₀) / S
  have hmem : (fun l ↦ x₀ l + t * dx l, fun i ↦ T₀ i + t * S) ∈ jointPolytope A B c := by
    intro r
    have hr0 := hz₀ r
    have hrAB := hAB r
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply] at hr0 ⊢
    calc ∑ l, A r l * (x₀ l + t * dx l) + ∑ i, B r i * (T₀ i + t * S)
        = (∑ l, A r l * x₀ l + ∑ i, B r i * T₀ i) +
            t * (∑ l, A r l * dx l + ∑ i, B r i * S) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm _ t, ← Finset.mul_sum]; ring
      _ ≤ c r := by rw [hrAB, mul_zero, add_zero]; exact hr0
  have hle : nuStar p α γ (jointPolytope A B c) ≤
      discRangeExp p α γ (fun i ↦ T₀ i + t * S) :=
    csInf_le hbdd ⟨_, hmem, rfl⟩
  rw [discRangeExp_add_const hp hα0 hαγ hγ1 T₀ (t * S)] at hle
  have hts : t * S = nuStar p α γ (jointPolytope A B c) - 1 - discRangeExp p α γ T₀ :=
    div_mul_cancel₀ _ hSne
  linarith

private lemma nuStar_le_rltObj_one [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hmin : ∀ i, 0 < p i) {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α 1 z.2) ''
      jointPolytope A B c))
    {u : RltPoint ιk ιn} (hu : u ∈ rltFeasible p 1 A B c) :
    nuStar p α 1 (jointPolytope A B c) ≤ rltObj p α 1 u := by
  have : Nonempty ιn := hp.nonempty
  rcases u with ⟨⟨x, T⟩, ⟨s, θ⟩, w', Tw, xw, θw, sw⟩
  rcases hu with ⟨hXT, hst, hw', hR1, _hR2, hR3, hR4, _hR5, hR6, _hR7, _hR8, hR9⟩
  have hw'0 : ∀ j, w' j = 0 := fun j ↦ by
    have h0 : ∑ k, w' k * p k = 0 := by simpa using hw'.2
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hw'.1 k).1 (hp.nonneg k)).mp h0 j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hterm0).resolve_right (hmin j).ne'
  have hθw0 : ∀ i j, θw i j = 0 := fun i j ↦ by
    have hsum0 : ∑ k, θw i k * p k = 0 := by simpa using hR6 i
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hR4 i k) (hp.nonneg k)).mp hsum0 j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hterm0).resolve_right (hmin j).ne'
  have hswTw : ∀ i j, Tw i j = sw j := fun i j ↦ by
    have hdiff_nn : ∀ k, 0 ≤ (sw k - Tw i k) * p k := fun k ↦ by
      have hk := hR1 i k
      dsimp only at hk
      rw [hθw0 i k, zero_add] at hk
      have hsw_ge : 0 ≤ sw k - Tw i k :=
        nonneg_of_mul_nonneg_left (by linarith) (hmin i)
      exact mul_nonneg hsw_ge (hp.nonneg k)
    have hsum0 : ∑ k, (sw k - Tw i k) * p k = 0 := by
      have hmul0 : (∑ k, (sw k - Tw i k) * p k) * p i = 0 := by
        calc (∑ k, (sw k - Tw i k) * p k) * p i
            = ∑ k, (0 + sw k * p i * p k - Tw i k * p i * p k) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ∑ k, (θw i k * p k + sw k * p i * p k - Tw i k * p i * p k) := by
                refine Finset.sum_congr rfl fun k _ ↦ by rw [hθw0 i k, zero_mul]
          _ = (1 - 1) * (θ i + s * p i - T i * p i) := hR3 i
          _ = 0 := by ring
      exact (mul_eq_zero.mp hmul0).resolve_right (hmin i).ne'
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hdiff_nn k).mp hsum0 j
      (Finset.mem_univ j)
    linarith [(mul_eq_zero.mp hterm0).resolve_right (hmin j).ne']
  let dx : ιk → ℝ := fun l ↦ ∑ j, xw l j * p j
  let S : ℝ := ∑ j, sw j * p j
  have hAB : ∀ r, ∑ l, A r l * dx l + ∑ i, B r i * S = 0 := fun r ↦ by
    have hr9 := hR9 r
    dsimp only at hr9
    simp only [sub_self, zero_mul, hw'.2, mul_zero, sub_zero] at hr9
    calc ∑ l, A r l * dx l + ∑ i, B r i * S
        = ∑ l, ∑ j, A r l * xw l j * p j + ∑ i, ∑ j, B r i * Tw i j * p j := by
            congr 1
            · refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hswTw i j]; ring
      _ = 0 := hr9
  have hS0 : S = 0 := jointPolytope_const_line hp hα0 hα1 le_rfl hXT_ne hbdd dx S hAB
  have hTw_diag : ∑ i, Tw i i * p i = 0 := by
    calc ∑ i, Tw i i * p i = ∑ i, sw i * p i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hswTw i i]
      _ = S := rfl
      _ = 0 := hS0
  have hbil_mem : ((x, T), (s, θ), (0 : ιn → ℝ)) ∈
      bilinearFeasible p 1 (jointPolytope A B c) :=
    ⟨hXT, hst, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hle : nuStar p α 1 (jointPolytope A B c) ≤ discRangeExp p α 1 T :=
    csInf_le hbdd ⟨(x, T), hXT, rfl⟩
  have hle_bil := hle.trans (discRangeExp_le_bilinearObj hp hα0 hα1 le_rfl hbil_mem)
  refine hle_bil.trans_eq ?_
  rw [bilinearObj_def, dualInnerObj_def, rltObj_def]
  dsimp only
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, hTw_diag,
    Finset.sum_sub_distrib]

private lemma rlt_j_pos_bound [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ_lt : γ < 1)
    (hmin : ∀ i, 1 - γ < p i) {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c))
    {w' : ιn → ℝ} {Tw : ιn → ιn → ℝ} {xw : ιk → ιn → ℝ} {θw : ιn → ιn → ℝ} {sw : ιn → ℝ}
    (hR1 : ∀ i j, 0 ≤ θw i j + sw j * p i - Tw i j * p i)
    (hR4 : ∀ i j, 0 ≤ θw i j)
    (hR7 : ∀ r j, ∑ l, A r l * xw l j + ∑ i, B r i * Tw i j - c r * w' j ≤ 0)
    {j : ιn} (hw'j : 0 < w' j) :
    (γ - α) * nuStar p α γ (jointPolytope A B c) ≤
      (1 - α) * (sw j / w' j) + ∑ i, θw i j / w' j - (1 - γ) * (Tw j j / w' j) := by
  classical
  have hpos_p : ∀ i, 0 < p i := fun i ↦ (sub_nonneg.mpr hγ_lt.le).trans_lt (hmin i)
  let xj : ιk → ℝ := fun l ↦ xw l j / w' j
  let Tj : ιn → ℝ := fun i ↦ Tw i j / w' j
  let sj : ℝ := sw j / w' j
  let θj : ιn → ℝ := fun i ↦ θw i j / w' j
  let vj : ιn → ℝ := weightSimplexVertex p γ j
  have hXTj : (xj, Tj) ∈ jointPolytope A B c := by
    rw [mem_jointPolytope_iff]
    intro r
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    have hr7 := hR7 r j
    have h1 : (∑ l, A r l * xj l) * w' j = ∑ l, A r l * xw l j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [xj]; field_simp [hw'j.ne']
    have h2 : (∑ i, B r i * Tj i) * w' j = ∑ i, B r i * Tw i j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Tj]; field_simp [hw'j.ne']
    have hmul_le : (∑ l, A r l * xj l + ∑ i, B r i * Tj i - c r) * w' j ≤ 0 := by
      rw [sub_mul, add_mul, h1, h2]
      exact hr7
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hmul_le hw'j)
  have hstj : (sj, θj) ∈ stPolytope p Tj := by
    refine ⟨fun i ↦ ?_, fun i ↦ div_nonneg (hR4 i j) hw'j.le⟩
    have hi1 := hR1 i j
    have hle0 := div_nonneg hi1 hw'j.le
    dsimp only [sj, θj, Tj]
    have hmul : (θw i j + sw j * p i - Tw i j * p i) / w' j =
        θw i j / w' j + (sw j / w' j) * p i - p i * (Tw i j / w' j) := by ring
    linarith
  have : Nonempty ιn := hp.nonempty
  have hvj : vj ∈ weightPolytope p γ := weightSimplexVertex_mem hγ_lt.le hmin j
  obtain ⟨wα, hwα, _, _, hPα, _⟩ :=
    exists_optimal_discTailIntegral hp ⟨hα0, hαγ.le.trans hγ_lt.le⟩ Tj
  have htail_α : discTailIntegral p α Tj ≤ (1 - α) * sj + ∑ i, θj i :=
    hPα.symm.trans_le (sum_mul_weight_le_dual hwα hstj)
  have hvj_val : ∑ i, Tj i * vj i * p i = (1 - γ) * (Tw j j / w' j) := by
    calc ∑ i, Tj i * vj i * p i
        = Tj j * ((1 - γ) / p j) * p j := by
            rw [Finset.sum_eq_single j]
            · simp [vj, weightSimplexVertex_apply]
            · intro i _ hi; simp [vj, weightSimplexVertex_apply, hi]
            · intro hj; exact False.elim (hj (Finset.mem_univ j))
      _ = (1 - γ) * (Tw j j / w' j) := by
            dsimp only [Tj]; field_simp [(hpos_p j).ne']
  have htail_γ : (1 - γ) * (Tw j j / w' j) ≤ discTailIntegral p γ Tj :=
    hvj_val ▸ le_csSup (bddAbove_weightPolytope_obj hp.nonneg γ Tj) ⟨vj, hvj, rfl⟩
  have hν_le : nuStar p α γ (jointPolytope A B c) ≤ discRangeExp p α γ Tj :=
    csInf_le hbdd ⟨(xj, Tj), hXTj, rfl⟩
  have hmul := (mul_le_mul_iff_of_pos_left (sub_pos.mpr hαγ)).mpr hν_le
  rw [discRangeExp_def, ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hαγ).ne', one_mul] at hmul
  exact hmul.trans (sub_le_sub htail_α htail_γ)

private lemma rlt_j_zero_bound [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ_lt : γ < 1)
    (hmin : ∀ i, 1 - γ < p i) {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c))
    {w' : ιn → ℝ} {Tw : ιn → ιn → ℝ} {xw : ιk → ιn → ℝ} {θw : ιn → ιn → ℝ} {sw : ιn → ℝ}
    (hR1 : ∀ i j, 0 ≤ θw i j + sw j * p i - Tw i j * p i)
    (hR4 : ∀ i j, 0 ≤ θw i j)
    (hR7 : ∀ r j, ∑ l, A r l * xw l j + ∑ i, B r i * Tw i j - c r * w' j ≤ 0)
    {j : ιn} (hw'0 : w' j = 0) :
    0 ≤ (1 - α) * sw j + ∑ i, θw i j - (1 - γ) * Tw j j := by
  classical
  have : Nonempty ιn := hp.nonempty
  have hpos_p : ∀ i, 0 < p i := fun i ↦ (sub_nonneg.mpr hγ_lt.le).trans_lt (hmin i)
  by_contra! hlt
  obtain ⟨⟨x₀, T₀⟩, hz₀⟩ := hXT_ne
  obtain ⟨⟨s₀, θ₀⟩, hst₀⟩ := nonempty_stPolytope p T₀
  let C₀ : ℝ := (1 - α) * s₀ + ∑ i, θ₀ i - (1 - γ) * T₀ j
  let Rj : ℝ := (1 - α) * sw j + ∑ i, θw i j - (1 - γ) * Tw j j
  let t : ℝ := (C₀ - (γ - α) * nuStar p α γ (jointPolytope A B c) + 1) / (-Rj)
  let t' := max t 1
  have ht'_pos : 0 < t' := zero_lt_one.trans_le (le_max_right _ _)
  let xt : ιk → ℝ := fun l ↦ x₀ l + t' * xw l j
  let Tt : ιn → ℝ := fun i ↦ T₀ i + t' * Tw i j
  let st : ℝ := s₀ + t' * sw j
  let θt : ιn → ℝ := fun i ↦ θ₀ i + t' * θw i j
  have hXTt : (xt, Tt) ∈ jointPolytope A B c := by
    rw [mem_jointPolytope_iff]
    intro r
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    have hr0 := hz₀ r
    have hr7 := hR7 r j
    rw [hw'0, mul_zero, sub_zero] at hr7
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply] at hr0
    have h1 : ∑ l, A r l * xt l = (∑ l, A r l * x₀ l) + t' * ∑ l, A r l * xw l j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by dsimp only [xt]; ring
    have h2 : ∑ i, B r i * Tt i = (∑ i, B r i * T₀ i) + t' * ∑ i, B r i * Tw i j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [Tt]; ring
    rw [h1, h2]
    have hle : (∑ l, A r l * x₀ l + ∑ i, B r i * T₀ i) +
        t' * (∑ l, A r l * xw l j + ∑ i, B r i * Tw i j) ≤ c r + t' * 0 :=
      add_le_add hr0 (mul_le_mul_of_nonneg_left hr7 ht'_pos.le)
    linarith only [hle]
  have hstt : (st, θt) ∈ stPolytope p Tt := by
    refine ⟨fun i ↦ ?_, fun i ↦ add_nonneg (hst₀.2 i) (mul_nonneg ht'_pos.le (hR4 i j))⟩
    have h0 := hst₀.1 i
    have h1 := mul_nonneg ht'_pos.le (hR1 i j)
    dsimp only [Tt, θt, st]; linarith only [h0, h1]
  let vj := weightSimplexVertex p γ j
  have hvj := weightSimplexVertex_mem hγ_lt.le hmin j
  obtain ⟨wα, hwα, _, _, hPα, _⟩ :=
    exists_optimal_discTailIntegral hp ⟨hα0, hαγ.le.trans hγ_lt.le⟩ Tt
  have htail_α : discTailIntegral p α Tt ≤ (1 - α) * st + ∑ i, θt i :=
    hPα.symm.trans_le (sum_mul_weight_le_dual hwα hstt)
  have hvj_val : ∑ i, Tt i * vj i * p i = (1 - γ) * Tt j := by
    calc ∑ i, Tt i * vj i * p i
        = Tt j * ((1 - γ) / p j) * p j := by
            rw [Finset.sum_eq_single j]
            · simp [vj, weightSimplexVertex_apply]
            · intro i _ hi; simp [vj, weightSimplexVertex_apply, hi]
            · intro hj; exact False.elim (hj (Finset.mem_univ j))
      _ = (1 - γ) * Tt j := by field_simp [(hpos_p j).ne']
  have htail_γ : (1 - γ) * Tt j ≤ discTailIntegral p γ Tt :=
    hvj_val ▸ le_csSup (bddAbove_weightPolytope_obj hp.nonneg γ Tt) ⟨vj, hvj, rfl⟩
  have hν_le : nuStar p α γ (jointPolytope A B c) ≤ discRangeExp p α γ Tt :=
    csInf_le hbdd ⟨(xt, Tt), hXTt, rfl⟩
  have hmul : (γ - α) * nuStar p α γ (jointPolytope A B c) ≤
      (1 - α) * st + ∑ i, θt i - (1 - γ) * Tt j := by
    have h := (mul_le_mul_iff_of_pos_left (sub_pos.mpr hαγ)).mpr hν_le
    rw [discRangeExp_def, ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hαγ).ne', one_mul] at h
    exact h.trans (sub_le_sub htail_α htail_γ)
  have hobj_eq : (1 - α) * st + ∑ i, θt i - (1 - γ) * Tt j = C₀ + t' * Rj := by
    have hsum_θ : ∑ i, θt i = (∑ i, θ₀ i) + t' * ∑ i, θw i j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    dsimp only [st, Tt, C₀, Rj]
    rw [hsum_θ]; ring
  rw [hobj_eq] at hmul
  have ht'Rj : t' * (-Rj) ≥ t * (-Rj) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (neg_pos.mpr hlt).le
  have ht_val : t * (-Rj) = C₀ - (γ - α) * nuStar p α γ (jointPolytope A B c) + 1 :=
    div_mul_cancel₀ _ (neg_pos.mpr hlt).ne'
  linarith only [hmul, ht'Rj, ht_val]

private lemma nuStar_le_rltObj_lt_one [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ_lt : γ < 1)
    (hmin : ∀ i, 1 - γ < p i) {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c))
    {u : RltPoint ιk ιn} (hu : u ∈ rltFeasible p γ A B c) :
    nuStar p α γ (jointPolytope A B c) ≤ rltObj p α γ u := by
  classical
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have hpos_p : ∀ i, 0 < p i := fun i ↦ h1γ.le.trans_lt (hmin i)
  rcases u with ⟨⟨x, T⟩, ⟨s, θ⟩, w', Tw, xw, θw, sw⟩
  rcases hu with ⟨_hXT, _hst, hw', hR1, _hR2, hR3, hR4, _hR5, hR6, hR7, _hR8, hR9⟩
  dsimp only at hw' hR1 hR3 hR4 hR6 hR7 hR9
  let dx : ιk → ℝ := fun l ↦ (1 - γ) * x l - ∑ j, xw l j * p j
  let dT : ιn → ℝ := fun i ↦ (1 - γ) * T i - ∑ j, Tw i j * p j
  let Δs : ℝ := (1 - γ) * s - ∑ j, sw j * p j
  have hdT_eq : ∀ i, dT i = Δs := fun i ↦ by
    have h3 := hR3 i
    have h6 := hR6 i
    have hmul : (Δs - dT i) * p i = 0 := by
      calc (Δs - dT i) * p i
          = (1 - γ) * (θ i + s * p i - T i * p i) -
              ∑ j, (θw i j * p j + sw j * p i * p j - Tw i j * p i * p j) := by
              simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
              rw [h6]
              have hsw_sum : (∑ j, sw j * p i * p j) = (∑ j, sw j * p j) * p i := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
              have hTw_sum : (∑ j, Tw i j * p i * p j) = (∑ j, Tw i j * p j) * p i := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
              rw [hsw_sum, hTw_sum]
              dsimp only [Δs, dT]; ring
        _ = 0 := by rw [h3, sub_self]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (hpos_p i).ne')).symm
  have hAB : ∀ r, ∑ l, A r l * dx l + ∑ i, B r i * Δs = 0 := fun r ↦ by
    have hr9 := hR9 r
    rw [hw'.2] at hr9
    have h1 : ∑ l, A r l * dx l =
        (1 - γ) * ∑ l, A r l * x l - ∑ l, ∑ j, A r l * xw l j * p j := by
      have hpt : ∀ l, A r l * dx l =
          (1 - γ) * (A r l * x l) - ∑ j, A r l * xw l j * p j := fun l ↦ by
        dsimp only [dx]; rw [mul_sub, Finset.mul_sum]
        refine congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 : ∑ i, B r i * Δs =
        (1 - γ) * ∑ i, B r i * T i - ∑ i, ∑ j, B r i * Tw i j * p j := by
      have hpt : ∀ i, B r i * Δs =
          (1 - γ) * (B r i * T i) - ∑ j, B r i * Tw i j * p j := fun i ↦ by
        rw [← hdT_eq i]; dsimp only [dT]; rw [mul_sub, Finset.mul_sum]
        refine congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, h2]
    linarith only [hr9]
  have hΔs0 : Δs = 0 := jointPolytope_const_line hp hα0 hαγ hγ_lt.le hXT_ne hbdd dx Δs hAB
  have hs_sum : (1 - γ) * s = ∑ j, sw j * p j := by linarith only [hΔs0]
  have hθ_sum : ∀ i, (1 - γ) * θ i = ∑ j, θw i j * p j := fun i ↦ (hR6 i).symm
  have hsum_j : ∀ j, w' j * p j * ((γ - α) * nuStar p α γ (jointPolytope A B c)) ≤
      p j * ((1 - α) * sw j + ∑ i, θw i j - (1 - γ) * Tw j j) := fun j ↦ by
    rcases (hw'.1 j).1.eq_or_lt with hw'0 | hw'pos
    · have hj := rlt_j_zero_bound hp hα0 hαγ hγ_lt hmin hXT_ne hbdd hR1 hR4 hR7 hw'0.symm
      rw [← hw'0, zero_mul, zero_mul]
      exact mul_nonneg (hpos_p j).le hj
    · have hj := rlt_j_pos_bound hp hα0 hαγ hγ_lt hmin hbdd hR1 hR4 hR7 hw'pos
      have hmul := mul_le_mul_of_nonneg_left hj (mul_pos hw'pos (hpos_p j)).le
      have hsum_θ : w' j * ∑ i, θw i j / w' j = ∑ i, θw i j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ mul_div_cancel₀ _ hw'pos.ne'
      refine hmul.trans_eq ?_
      calc w' j * p j * ((1 - α) * (sw j / w' j) + ∑ i, θw i j / w' j -
              (1 - γ) * (Tw j j / w' j))
          = p j * ((1 - α) * (w' j * (sw j / w' j)) + (w' j * ∑ i, θw i j / w' j) -
              (1 - γ) * (w' j * (Tw j j / w' j))) := by ring
        _ = p j * ((1 - α) * sw j + ∑ i, θw i j - (1 - γ) * Tw j j) := by
            rw [mul_div_cancel₀ _ hw'pos.ne', hsum_θ, mul_div_cancel₀ _ hw'pos.ne']
  have htot := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hsum_j j
  have hLHS : ∑ j, w' j * p j * ((γ - α) * nuStar p α γ (jointPolytope A B c)) =
      (1 - γ) * ((γ - α) * nuStar p α γ (jointPolytope A B c)) := by
    rw [← Finset.sum_mul, hw'.2]
  have hRHS : ∑ j, p j * ((1 - α) * sw j + ∑ i, θw i j - (1 - γ) * Tw j j) =
      (1 - γ) * ((1 - α) * s + ∑ i, θ i - ∑ i, Tw i i * p i) := by
    have h1 : ∑ j, p j * ((1 - α) * sw j) = (1 - γ) * ((1 - α) * s) := by
      calc ∑ j, p j * ((1 - α) * sw j) = (1 - α) * ∑ j, sw j * p j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (1 - α) * ((1 - γ) * s) := by rw [← hs_sum]
        _ = (1 - γ) * ((1 - α) * s) := by ring
    have h2 : ∑ j, p j * (∑ i, θw i j) = (1 - γ) * ∑ i, θ i := by
      calc ∑ j, p j * (∑ i, θw i j) = ∑ i, ∑ j, θw i j * p j := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i, (1 - γ) * θ i := Finset.sum_congr rfl fun i _ ↦ (hθ_sum i).symm
        _ = (1 - γ) * ∑ i, θ i := by rw [Finset.mul_sum]
    have h3 : ∑ j, p j * ((1 - γ) * Tw j j) = (1 - γ) * ∑ j, Tw j j * p j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1, h2, h3]
  rw [hLHS, hRHS] at htot
  have hmul_nu := (mul_le_mul_iff_of_pos_left h1γ).mp htot
  rw [rltObj_def]
  dsimp only
  rw [Finset.sum_sub_distrib, mul_comm (γ - α)⁻¹]
  exact (le_mul_inv_iff₀ (sub_pos.mpr hαγ)).mpr (by linarith only [hmul_nu])

/-- Key pointwise lower bound for RLT exactness: whenever `1 - γ < p i` for all `i`,
`jointPolytope A B c` is nonempty, and `nuStar` is bounded below, every feasible point
`u ∈ rltFeasible p γ A B c` satisfies `nuStar ≤ rltObj p α γ u`. -/
theorem nuStar_le_rltObj_of_lt_min_prob [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    (hmin : ∀ i, 1 - γ < p i) {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c))
    {u : RltPoint ιk ιn} (hu : u ∈ rltFeasible p γ A B c) :
    nuStar p α γ (jointPolytope A B c) ≤ rltObj p α γ u := by
  rcases hγ1.eq_or_lt with rfl | hγ_lt
  · exact nuStar_le_rltObj_one hp hα0 hαγ (fun i ↦ by simpa using hmin i) hXT_ne hbdd hu
  · exact nuStar_le_rltObj_lt_one hp hα0 hαγ hγ_lt hmin hXT_ne hbdd hu

/-- First-level RLT exactness on simplex weight polytopes: when `1 - γ < p i` for all `i`,
`jointPolytope A B c` is nonempty, and `nuStar` is bounded below,
`rltStar p α γ A B c = nuStar p α γ (jointPolytope A B c)`. -/
theorem rltStar_eq_nuStar_of_lt_min_prob [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1)
    (hmin : ∀ i, 1 - γ < p i) {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd : BddBelow ((fun z : (ιk → ℝ) × (ιn → ℝ) ↦ discRangeExp p α γ z.2) ''
      jointPolytope A B c)) :
    rltStar p α γ A B c = nuStar p α γ (jointPolytope A B c) := by
  have hrlt_ne : (rltFeasible p γ A B c).Nonempty := by
    obtain ⟨z, hz⟩ := hXT_ne
    obtain ⟨q, hq⟩ := nonempty_stPolytope p z.2
    obtain ⟨w', hw'⟩ := nonempty_weightPolytope hp.sum_eq_one ⟨hα0.trans hαγ.le, hγ1⟩
    exact ⟨rltExactLift (z, q, w'), rltExactLift_mem_rltFeasible ⟨hz, hq, hw'⟩⟩
  have hrlt_bdd : BddBelow (rltObj p α γ '' rltFeasible p γ A B c) := by
    refine ⟨nuStar p α γ (jointPolytope A B c), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact nuStar_le_rltObj_of_lt_min_prob hp hα0 hαγ hγ1 hmin hXT_ne hbdd hu
  exact le_antisymm (rltStar_le_nuStar hp hα0 hαγ hγ1 hXT_ne hrlt_bdd)
    (le_csInf (hrlt_ne.image _) fun _ ⟨_, hu, h⟩ ↦
      h ▸ nuStar_le_rltObj_of_lt_min_prob hp hα0 hαγ hγ1 hmin hXT_ne hbdd hu)

end Proposition4SimplexExactness

/-! ### Proposition 5: Tightened RLT formulation `(R_I)` -/

section Proposition5TightenedRLT

variable {ιl ιk ιn : Type*}

/-- Product-constraint linearization with diagonal bounds `θ^w_{ii} ≤ θ_i` omitted so they can
be replaced by `θ_i = θ^w_{ii}` in `tightenedRltFeasible`. -/
def tightenedRltTableConstraints [Fintype ιk] [Fintype ιn] (p : ιn → ℝ) (γ : ℝ)
    (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ) (c : ιl → ℝ) (u : RltPoint ιk ιn) : Prop :=
  let x := u.1.1
  let T := u.1.2
  let s := u.2.1.1
  let θ := u.2.1.2
  let w' := u.2.2.1
  let Tw := u.2.2.2.1
  let xw := u.2.2.2.2.1
  let θw := u.2.2.2.2.2.1
  let sw := u.2.2.2.2.2.2
  (∀ i j, 0 ≤ θw i j + sw j * p i - Tw i j * p i) ∧
  (∀ i j, 0 ≤ (θ i + s * p i - T i * p i) - (θw i j + sw j * p i - Tw i j * p i)) ∧
  (∀ i, ∑ j, (θw i j * p j + sw j * p i * p j - Tw i j * p i * p j) =
    (1 - γ) * (θ i + s * p i - T i * p i)) ∧
  (∀ i j, 0 ≤ θw i j) ∧
  (∀ i j, i ≠ j → θw i j ≤ θ i) ∧
  (∀ i, ∑ j, θw i j * p j = (1 - γ) * θ i) ∧
  (∀ r j, ∑ l, A r l * xw l j + ∑ i, B r i * Tw i j - c r * w' j ≤ 0) ∧
  (∀ r j, (∑ l, A r l * x l + ∑ i, B r i * T i - c r) -
    (∑ l, A r l * xw l j + ∑ i, B r i * Tw i j - c r * w' j) ≤ 0) ∧
  (∀ r, ∑ l, ∑ j, A r l * xw l j * p j + ∑ i, ∑ j, B r i * Tw i j * p j -
    c r * ∑ j, w' j * p j =
    (1 - γ) * (∑ l, A r l * x l + ∑ i, B r i * T i - c r))

/-- Tightened RLT feasible set obtained from `rltFeasible` by replacing `θ^w_{ii} ≤ θ_i` with
`θ_i = θ^w_{ii}` and replacing `T_i p_i ≤ θ_i + s p_i` with
`θ_i + s^w_i p_i - T^w_{ii} p_i = 0` and `0 ≤ s - s^w_i - T_i + T^w_{ii}`. -/
def tightenedRltFeasible [Fintype ιk] [Fintype ιn] (p : ιn → ℝ) (γ : ℝ)
    (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ) (c : ιl → ℝ) : Set (RltPoint ιk ιn) :=
  {u | u.1 ∈ jointPolytope A B c ∧
    (∀ i, 0 ≤ u.2.1.2 i) ∧
    u.2.2.1 ∈ weightPolytope p γ ∧
    tightenedRltTableConstraints p γ A B c u ∧
    (∀ i, u.2.1.2 i = u.2.2.2.2.2.1 i i) ∧
    (∀ i, u.2.1.2 i + u.2.2.2.2.2.2 i * p i - u.2.2.2.1 i i * p i = 0) ∧
    (∀ i, 0 ≤ u.2.1.1 - u.2.2.2.2.2.2 i - u.1.2 i + u.2.2.2.1 i i)}

/-- Unfolding identity for `tightenedRltFeasible`. -/
lemma tightenedRltFeasible_def [Fintype ιk] [Fintype ιn] (p : ιn → ℝ) (γ : ℝ)
    (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ) (c : ιl → ℝ) :
    tightenedRltFeasible p γ A B c =
      {u | u.1 ∈ jointPolytope A B c ∧
        (∀ i, 0 ≤ u.2.1.2 i) ∧
        u.2.2.1 ∈ weightPolytope p γ ∧
        tightenedRltTableConstraints p γ A B c u ∧
        (∀ i, u.2.1.2 i = u.2.2.2.2.2.1 i i) ∧
        (∀ i, u.2.1.2 i + u.2.2.2.2.2.2 i * p i - u.2.2.2.1 i i * p i = 0) ∧
        (∀ i, 0 ≤ u.2.1.1 - u.2.2.2.2.2.2 i - u.1.2 i + u.2.2.2.1 i i)} :=
  rfl

/-- Membership characterization for `tightenedRltFeasible`. -/
@[simp, grind =]
lemma mem_tightenedRltFeasible_iff [Fintype ιk] [Fintype ιn] {p : ιn → ℝ} {γ : ℝ}
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ} {u : RltPoint ιk ιn} :
    u ∈ tightenedRltFeasible p γ A B c ↔
      u.1 ∈ jointPolytope A B c ∧
        (∀ i, 0 ≤ u.2.1.2 i) ∧
        u.2.2.1 ∈ weightPolytope p γ ∧
        tightenedRltTableConstraints p γ A B c u ∧
        (∀ i, u.2.1.2 i = u.2.2.2.2.2.1 i i) ∧
        (∀ i, u.2.1.2 i + u.2.2.2.2.2.2 i * p i - u.2.2.2.1 i i * p i = 0) ∧
        (∀ i, 0 ≤ u.2.1.1 - u.2.2.2.2.2.2 i - u.1.2 i + u.2.2.2.1 i i) :=
  Iff.rfl

/-- Optimal value $\mathrm{R}_{\mathrm{I}}^*$ of the tightened RLT relaxation. -/
noncomputable def tightenedRltStar [Fintype ιk] [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ)
    (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ) (c : ιl → ℝ) : ℝ :=
  sInf (rltObj p α γ '' tightenedRltFeasible p γ A B c)

/-- Unfolding identity for `tightenedRltStar`. -/
lemma tightenedRltStar_def [Fintype ιk] [Fintype ιn] (p : ιn → ℝ) (α γ : ℝ)
    (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ) (c : ιl → ℝ) :
    tightenedRltStar p α γ A B c = sInf (rltObj p α γ '' tightenedRltFeasible p γ A B c) :=
  rfl

/-- Whenever `0 ≤ p i` for all `i`, every point of `tightenedRltFeasible` satisfies the
original RLT constraints `rltFeasible`. -/
theorem tightenedRltFeasible_subset_rltFeasible [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : ∀ i, 0 ≤ p i) (γ : ℝ) (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ) (c : ιl → ℝ) :
    tightenedRltFeasible p γ A B c ⊆ rltFeasible p γ A B c := by
  rintro u ⟨hxt, hθ_nn, hw', htbl, heq_θ, heq_b1, hge_b2⟩
  refine ⟨hxt, ⟨fun i ↦ ?_, hθ_nn⟩, hw', ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right (hge_b2 i) (hp i)
    have heq := heq_b1 i
    linarith
  · obtain ⟨c1, c2, c3, c4, c5_off, c6, c7, c8, c9⟩ := htbl
    refine ⟨c1, c2, c3, c4, fun i j ↦ ?_, c6, c7, c8, c9⟩
    by_cases hij : i = j
    · subst hij; exact (heq_θ i).symm.le
    · exact c5_off i j hij

/-- Convexity of the tightened RLT feasible set `tightenedRltFeasible p γ A B c`. -/
theorem convex_tightenedRltFeasible [Fintype ιk] [Fintype ιn] (p : ιn → ℝ) (γ : ℝ)
    (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ) (c : ιl → ℝ) :
    Convex ℝ (tightenedRltFeasible p γ A B c) := by
  intro u hu v hv a b ha hb hab
  obtain ⟨hxt_u, hθ_u, hw_u, htbl_u, heqθ_u, heqb1_u, hgeb2_u⟩ := hu
  obtain ⟨hxt_v, hθ_v, hw_v, htbl_v, heqθ_v, heqb1_v, hgeb2_v⟩ := hv
  have htbl_comb : tightenedRltTableConstraints p γ A B c (a • u + b • v) := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_,
      fun i ↦ ?_, fun r j ↦ ?_, fun r j ↦ ?_, fun r ↦ ?_⟩
    · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      have h1 := mul_nonneg ha (htbl_u.1 i j)
      have h2 := mul_nonneg hb (htbl_v.1 i j)
      linarith
    · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      have h1 := mul_nonneg ha (htbl_u.2.1 i j)
      have h2 := mul_nonneg hb (htbl_v.2.1 i j)
      linarith
    · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      have h1 := htbl_u.2.2.1 i
      have h2 := htbl_v.2.2.1 i
      calc ∑ j, ((a * u.2.2.2.2.2.1 i j + b * v.2.2.2.2.2.1 i j) * p j +
            (a * u.2.2.2.2.2.2 j + b * v.2.2.2.2.2.2 j) * p i * p j -
            (a * u.2.2.2.1 i j + b * v.2.2.2.1 i j) * p i * p j)
          = a * ∑ j, (u.2.2.2.2.2.1 i j * p j + u.2.2.2.2.2.2 j * p i * p j -
              u.2.2.2.1 i j * p i * p j) +
            b * ∑ j, (v.2.2.2.2.2.1 i j * p j + v.2.2.2.2.2.2 j * p i * p j -
              v.2.2.2.1 i j * p i * p j) := by
              simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (1 - γ) * ((a * u.2.1.2 i + b * v.2.1.2 i) +
              (a * u.2.1.1 + b * v.2.1.1) * p i - (a * u.1.2 i + b * v.1.2 i) * p i) := by
              rw [h1, h2]; ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (htbl_u.2.2.2.1 i j))
        (mul_nonneg hb (htbl_v.2.2.2.1 i j))
    · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (htbl_u.2.2.2.2.1 i j hij) ha
      have h2 := mul_le_mul_of_nonneg_left (htbl_v.2.2.2.2.1 i j hij) hb
      linarith
    · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      have h1 := htbl_u.2.2.2.2.2.1 i
      have h2 := htbl_v.2.2.2.2.2.1 i
      calc ∑ j, (a * u.2.2.2.2.2.1 i j + b * v.2.2.2.2.2.1 i j) * p j
          = a * ∑ j, u.2.2.2.2.2.1 i j * p j + b * ∑ j, v.2.2.2.2.2.1 i j * p j := by
              simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (1 - γ) * (a * u.2.1.2 i + b * v.2.1.2 i) := by rw [h1, h2]; ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      have h1 := mul_nonpos_of_nonneg_of_nonpos ha (htbl_u.2.2.2.2.2.2.1 r j)
      have h2 := mul_nonpos_of_nonneg_of_nonpos hb (htbl_v.2.2.2.2.2.2.1 r j)
      have hA : ∑ l, A r l * (a * u.2.2.2.2.1 l j + b * v.2.2.2.2.1 l j) =
          a * ∑ l, A r l * u.2.2.2.2.1 l j + b * ∑ l, A r l * v.2.2.2.2.1 l j := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      have hB : ∑ i, B r i * (a * u.2.2.2.1 i j + b * v.2.2.2.1 i j) =
          a * ∑ i, B r i * u.2.2.2.1 i j + b * ∑ i, B r i * v.2.2.2.1 i j := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hcr : c r * (a * u.2.2.1 j + b * v.2.2.1 j) =
          a * (c r * u.2.2.1 j) + b * (c r * v.2.2.1 j) := by ring
      linarith
    · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      have h1 := mul_nonpos_of_nonneg_of_nonpos ha (htbl_u.2.2.2.2.2.2.2.1 r j)
      have h2 := mul_nonpos_of_nonneg_of_nonpos hb (htbl_v.2.2.2.2.2.2.2.1 r j)
      have hA1 : ∑ l, A r l * (a * u.1.1 l + b * v.1.1 l) =
          a * ∑ l, A r l * u.1.1 l + b * ∑ l, A r l * v.1.1 l := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      have hB1 : ∑ i, B r i * (a * u.1.2 i + b * v.1.2 i) =
          a * ∑ i, B r i * u.1.2 i + b * ∑ i, B r i * v.1.2 i := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hA2 : ∑ l, A r l * (a * u.2.2.2.2.1 l j + b * v.2.2.2.2.1 l j) =
          a * ∑ l, A r l * u.2.2.2.2.1 l j + b * ∑ l, A r l * v.2.2.2.2.1 l j := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      have hB2 : ∑ i, B r i * (a * u.2.2.2.1 i j + b * v.2.2.2.1 i j) =
          a * ∑ i, B r i * u.2.2.2.1 i j + b * ∑ i, B r i * v.2.2.2.1 i j := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hcr1 : c r * (a * u.2.2.1 j + b * v.2.2.1 j) =
          a * (c r * u.2.2.1 j) + b * (c r * v.2.2.1 j) := by ring
      have hcr0 : c r = a * c r + b * c r := by linear_combination -c r * hab
      linarith
    · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      have h1 := htbl_u.2.2.2.2.2.2.2.2 r
      have h2 := htbl_v.2.2.2.2.2.2.2.2 r
      have hA : ∑ l, ∑ j, A r l * (a * u.2.2.2.2.1 l j + b * v.2.2.2.2.1 l j) * p j =
          a * ∑ l, ∑ j, A r l * u.2.2.2.2.1 l j * p j +
            b * ∑ l, ∑ j, A r l * v.2.2.2.2.1 l j * p j := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hB : ∑ i, ∑ j, B r i * (a * u.2.2.2.1 i j + b * v.2.2.2.1 i j) * p j =
          a * ∑ i, ∑ j, B r i * u.2.2.2.1 i j * p j +
            b * ∑ i, ∑ j, B r i * v.2.2.2.1 i j * p j := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hw : ∑ j, (a * u.2.2.1 j + b * v.2.2.1 j) * p j =
          a * ∑ j, u.2.2.1 j * p j + b * ∑ j, v.2.2.1 j * p j := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hA0 : ∑ l, A r l * (a * u.1.1 l + b * v.1.1 l) =
          a * ∑ l, A r l * u.1.1 l + b * ∑ l, A r l * v.1.1 l := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      have hB0 : ∑ i, B r i * (a * u.1.2 i + b * v.1.2 i) =
          a * ∑ i, B r i * u.1.2 i + b * ∑ i, B r i * v.1.2 i := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hA, hB, hw, hA0, hB0]
      linear_combination a * h1 + b * h2 - (1 - γ) * c r * hab
  refine ⟨convex_jointPolytope A B c hxt_u hxt_v ha hb hab,
    fun i ↦ add_nonneg (mul_nonneg ha (hθ_u i)) (mul_nonneg hb (hθ_v i)),
    convex_weightPolytope p γ hw_u hw_v ha hb hab, htbl_comb,
    fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [heqθ_u i, heqθ_v i]
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination a * (heqb1_u i) + b * (heqb1_v i)
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have h1 := mul_nonneg ha (hgeb2_u i)
    have h2 := mul_nonneg hb (hgeb2_v i)
    linarith

/-- Whenever `0 ≤ p i` for all `i`, `rltStar ≤ tightenedRltStar`. -/
theorem rltStar_le_tightenedRltStar [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : ∀ i, 0 ≤ p i) (α γ : ℝ) (A : Matrix ιl ιk ℝ) (B : Matrix ιl ιn ℝ) (c : ιl → ℝ)
    (hne : (tightenedRltFeasible p γ A B c).Nonempty)
    (hbdd : BddBelow (rltObj p α γ '' rltFeasible p γ A B c)) :
    rltStar p α γ A B c ≤ tightenedRltStar p α γ A B c := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact csInf_le hbdd ⟨u, tightenedRltFeasible_subset_rltFeasible hp γ A B c hu, rfl⟩

private lemma exists_tightenedRlt_mem_eq_discRangeExp [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {b : ℕ} (hb : 1 < b) {α : ℝ}
    (hα_lo : algoAlpha hp hγ0 hγ1 hb ≤ α) (hα_hi : α < γ)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    {z : (ιk → ℝ) × (ιn → ℝ)} (hz : z ∈ jointPolytope A B c) :
    ∃ u ∈ tightenedRltFeasible p γ A B c, rltObj p α γ u = discRangeExp p α γ z.2 := by
  classical
  have : Nonempty ιn := hp.nonempty
  have hα_pos : 0 < α := (algoAlpha_pos hp hγ0 hγ1 hb).trans_le hα_lo
  set s := finVaR p γ z.2
  let θ : ιn → ℝ := fun i ↦ p i * max (z.2 i - s) 0
  obtain ⟨w'₀, hw'₀, _, _, hPγ, _⟩ := exists_optimal_discTailIntegral hp ⟨hγ0.le, hγ1⟩ z.2
  let w' : ιn → ℝ := fun i ↦ if p i = 0 then (if s < z.2 i then 1 else 0) else w'₀ i
  have hw' : w' ∈ weightPolytope p γ := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp only [w']; split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨le_rfl, zero_le_one⟩
      · exact hw'₀.1 i
    · calc ∑ i, w' i * p i = ∑ i, w'₀ i * p i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [w']; split_ifs with hpi <;> simp [hpi]
        _ = 1 - γ := hw'₀.2
  have hopt_w' : ∑ i, z.2 i * w' i * p i = discTailIntegral p γ z.2 := by
    calc ∑ i, z.2 i * w' i * p i = ∑ i, z.2 i * w'₀ i * p i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [w']; split_ifs with hpi <;> simp [hpi]
      _ = discTailIntegral p γ z.2 := hPγ
  have hst : (s, θ) ∈ stPolytope p z.2 := by
    refine ⟨fun i ↦ ?_, fun i ↦ mul_nonneg (hp.nonneg i) (le_max_right _ _)⟩
    have h := mul_le_mul_of_nonneg_left (le_max_left (z.2 i - s) 0) (hp.nonneg i)
    dsimp only [θ]; linarith
  have hα_lt1 : α < 1 := hα_hi.trans_le hγ1
  have hs_eq : finVaR p α z.2 = s := by
    have hno_jump : ∀ S : Finset ιn, α ≤ ∑ i ∈ S, p i → γ ≤ ∑ i ∈ S, p i := fun S hS ↦ by
      have hk_spec := Nat.find_spec (exists_algoStop_lt_gamma hp hγ0 hγ1 hb)
      exact (le_algoSubproblemOpt_iff (γ := γ) hp
        ((algoAlphaSeq_lt hγ0 hb _).le.trans hγ1)).mp hk_spec S (hα_lo.trans hS)
    have hset : {η : ℝ | α ≤ finCdf p z.2 η} = {η : ℝ | γ ≤ finCdf p z.2 η} := by
      ext η
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun hη ↦ ?_, fun hη ↦ hα_hi.le.trans hη⟩
      rw [finCdf_apply] at hη ⊢
      have hsum_eq : ∀ f : ιn → ℝ, ∀ P : ιn → Prop, [DecidablePred P] →
          (∑ i : ιn, {i | P i}.indicator f i) = ∑ i ∈ Finset.univ.filter P, f i := by
        intro f P _; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
        have a1 : ∑ i ∈ Finset.univ.filter P, {i | P i}.indicator f i =
            ∑ i ∈ Finset.univ.filter P, f i :=
          Finset.sum_congr rfl fun i hi ↦ Set.indicator_of_mem (Finset.mem_filter.mp hi).2 f
        have a2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ P i), {i | P i}.indicator f i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hi).2 f
        rw [a1, a2, add_zero]
      rw [hsum_eq] at hη ⊢
      exact hno_jump _ hη
    rw [finVaR_def, hset, ← finVaR_def]
  have hdual_α : (1 - α) * s + ∑ i, θ i = discTailIntegral p α z.2 := by
    rw [discTailIntegral_eq_mul_finCVaR hp ⟨hα_pos.le, hα_lt1⟩ z.2,
      finCVaR_of_mem_Ioo p ⟨hα_pos, hα_lt1⟩ z.2, mul_add,
      mul_inv_cancel_left₀ (sub_pos.mpr hα_lt1).ne', hs_eq]
  have hgt_imp_1 : ∀ i, 0 < p i → s < z.2 i → w' i = 1 := fun i hpi hgt ↦ by
    rcases hγ1.eq_or_lt with rfl | hγ_lt
    · exfalso
      have hcdf_le : finCdf p z.2 s ≤ 1 := by
        rw [finCdf_apply, ← hp.sum_eq_one]
        exact Finset.sum_le_sum fun j _ ↦ by by_cases hj : z.2 j ≤ s <;> simp [hj, hp.nonneg j]
      have hcdf : finCdf p z.2 s = 1 :=
        le_antisymm hcdf_le (le_finCdf_finVaR hp ⟨zero_lt_one, le_rfl⟩ z.2)
      have hle : finCdf p z.2 s + p i ≤ 1 := by
        have hpi_sum : p i = ∑ j : ιn, (if i = j then p j else 0) := by simp
        rw [finCdf_apply, hpi_sum, ← Finset.sum_add_distrib, ← hp.sum_eq_one]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hji : i = j
        · subst hji; simp [not_le.mpr hgt]
        · by_cases hj : z.2 j ≤ s <;> simp [hji, hj, hp.nonneg j]
      linarith
    · have hD_γ : discTailIntegral p γ z.2 = (1 - γ) * s + ∑ i, p i * max (z.2 i - s) 0 := by
        rw [discTailIntegral_eq_mul_finCVaR hp ⟨hγ0.le, hγ_lt⟩ z.2,
          finCVaR_of_mem_Ioo p ⟨hγ0, hγ_lt⟩ z.2, mul_add,
          mul_inv_cancel_left₀ (sub_pos.mpr hγ_lt).ne']
      have hterm1 : ∀ j, z.2 j * w' j * p j ≤
          w' j * (p j * max (z.2 j - s) 0 + s * p j) := fun j ↦ by
        have h := mul_le_mul_of_nonneg_left (hst.1 j) (hw'.1 j).1; dsimp only [θ] at h; linarith
      have hterm2 : ∀ j, w' j * (p j * max (z.2 j - s) 0 + s * p j) ≤
          p j * max (z.2 j - s) 0 + s * (w' j * p j) := fun j ↦ by
        have h := mul_le_mul_of_nonneg_right (hw'.1 j).2 (hst.2 j); dsimp only [θ] at h; linarith
      have hsum_eq : ∑ j, (p j * max (z.2 j - s) 0 + s * (w' j * p j) -
          z.2 j * w' j * p j) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hw'.2, hopt_w',
          hD_γ]; ring
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr
        ((hterm1 j).trans (hterm2 j))).mp hsum_eq i (Finset.mem_univ i)
      have hcs2_le : (1 - w' i) * (p i * max (z.2 i - s) 0) ≤ 0 := by
        have hmul_id : w' i * (p i * max (z.2 i - s) 0 + s * p i) =
            w' i * (p i * max (z.2 i - s) 0) + s * (w' i * p i) := by ring
        have hring : (1 - w' i) * (p i * max (z.2 i - s) 0) =
            (p i * max (z.2 i - s) 0 + s * (w' i * p i) - z.2 i * w' i * p i) -
              (w' i * (p i * max (z.2 i - s) 0) + s * (w' i * p i) - z.2 i * w' i * p i) := by
          ring
        linarith [hi0, hterm1 i, hmul_id, hring]
      have hcs2 : (1 - w' i) * (p i * max (z.2 i - s) 0) = 0 :=
        le_antisymm hcs2_le
          (mul_nonneg (sub_nonneg.mpr (hw'.1 i).2) (mul_nonneg (hp.nonneg i) (le_max_right _ _)))
      have hθ_pos : 0 < p i * max (z.2 i - s) 0 :=
        mul_pos hpi (by rw [max_eq_left (sub_nonneg.mpr hgt.le)]; exact sub_pos.mpr hgt)
      have h1w : 1 - w' i = 0 := (mul_eq_zero.mp hcs2).resolve_right hθ_pos.ne'
      linarith
  have hlt_imp_0p : ∀ i, z.2 i < s → w' i * p i = 0 := fun i hlt ↦ by
    rcases (hp.nonneg i).eq_or_lt with hpi | hpi
    · simp [← hpi]
    · rcases hγ1.eq_or_lt with rfl | hγ_lt
      · have h0 : ∑ j, w' j * p j = 0 := by simpa using hw'.2
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_nonneg (hw'.1 j).1 (hp.nonneg j)).mp h0 i (Finset.mem_univ i)
      · have hD_γ : discTailIntegral p γ z.2 = (1 - γ) * s + ∑ i, p i * max (z.2 i - s) 0 := by
          rw [discTailIntegral_eq_mul_finCVaR hp ⟨hγ0.le, hγ_lt⟩ z.2,
            finCVaR_of_mem_Ioo p ⟨hγ0, hγ_lt⟩ z.2, mul_add,
            mul_inv_cancel_left₀ (sub_pos.mpr hγ_lt).ne']
        have hterm1 : ∀ j, z.2 j * w' j * p j ≤
            w' j * (p j * max (z.2 j - s) 0 + s * p j) := fun j ↦ by
          have h := mul_le_mul_of_nonneg_left (hst.1 j) (hw'.1 j).1; dsimp only [θ] at h; linarith
        have hterm2 : ∀ j, w' j * (p j * max (z.2 j - s) 0 + s * p j) ≤
            p j * max (z.2 j - s) 0 + s * (w' j * p j) := fun j ↦ by
          have h := mul_le_mul_of_nonneg_right (hw'.1 j).2 (hst.2 j)
          dsimp only [θ] at h
          linarith
        have hsum_eq : ∑ j, (p j * max (z.2 j - s) 0 + s * (w' j * p j) -
            z.2 j * w' j * p j) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hw'.2, hopt_w',
            hD_γ]; ring
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr
          ((hterm1 j).trans (hterm2 j))).mp hsum_eq i (Finset.mem_univ i)
        have hθ0 : p i * max (z.2 i - s) 0 = 0 := by
          simp [max_eq_right (sub_nonpos.mpr hlt.le)]
        have hpos : 0 < s * p i - p i * z.2 i := by nlinarith
        have hcs1_le : w' i * (s * p i - p i * z.2 i) ≤ 0 := by
          have hmul_id : w' i * (p i * max (z.2 i - s) 0 + s * p i) =
              w' i * (p i * max (z.2 i - s) 0) + s * (w' i * p i) := by ring
          have hring : w' i * (s * p i - p i * z.2 i) =
              w' i * (p i * max (z.2 i - s) 0 + s * p i) - z.2 i * w' i * p i -
                w' i * (p i * max (z.2 i - s) 0) := by ring
          have h0w : w' i * (p i * max (z.2 i - s) 0) = 0 := by rw [hθ0, mul_zero]
          linarith [hi0, hterm2 i, hθ0, hmul_id, hring, h0w]
        have hcs1 : w' i * (s * p i - p i * z.2 i) = 0 :=
          le_antisymm hcs1_le (mul_nonneg (hw'.1 i).1 hpos.le)
        rw [(mul_eq_zero.mp hcs1).resolve_right hpos.ne', zero_mul]
  let u : RltPoint ιk ιn := rltExactLift (z, (s, θ), w')
  have hu_rlt : u ∈ rltFeasible p γ A B c := rltExactLift_mem_rltFeasible ⟨hz, hst, hw'⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hu_rlt.2.2.2
  refine ⟨u, ⟨hu_rlt.1, hu_rlt.2.1.2, hu_rlt.2.2.1,
    ⟨c1, c2, c3, c4, fun i j _ ↦ c5 i j, c6, c7, c8, c9⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    dsimp only [u]
    rw [rltExactLift_def]
    dsimp only
    rcases le_or_gt (z.2 i) s with hle | hgt
    · simp [θ, max_eq_right (sub_nonpos.mpr hle)]
    · rcases (hp.nonneg i).eq_or_lt with hpi | hpi
      · simp [θ, ← hpi]
      · rw [hgt_imp_1 i hpi hgt, mul_one]
  · intro i
    dsimp only [u]
    rw [rltExactLift_def]
    dsimp only
    rcases lt_trichotomy (z.2 i) s with hlt | heq | hgt
    · have hθ0 : θ i = 0 := by simp [θ, max_eq_right (sub_nonpos.mpr hlt.le)]
      rw [hθ0, zero_add]
      have hwp := hlt_imp_0p i hlt
      calc s * w' i * p i - z.2 i * w' i * p i = (s - z.2 i) * (w' i * p i) := by ring
        _ = 0 := by rw [hwp, mul_zero]
    · simp [θ, heq]
    · rcases (hp.nonneg i).eq_or_lt with hpi | hpi
      · simp [θ, ← hpi]
      · rw [hgt_imp_1 i hpi hgt, mul_one, mul_one]
        dsimp only [θ]; rw [max_eq_left (sub_nonneg.mpr hgt.le)]; ring
  · intro i
    dsimp only [u]
    rw [rltExactLift_def]
    dsimp only
    have hfac : s - s * w' i - z.2 i + z.2 i * w' i = (1 - w' i) * (s - z.2 i) := by ring
    rw [hfac]
    rcases le_or_gt (z.2 i) s with hle | hgt
    · exact mul_nonneg (sub_nonneg.mpr (hw'.1 i).2) (sub_nonneg.mpr hle)
    · have hw1 : w' i = 1 := by
        rcases (hp.nonneg i).eq_or_lt with hpi | hpi
        · simp [w', ← hpi, hgt]
        · exact hgt_imp_1 i hpi hgt
      rw [hw1, sub_self, zero_mul]
  · rw [rltObj_rltExactLift, bilinearObj_def, dualInnerObj_def, hdual_α, discRangeExp_def]
    simp_rw [mul_right_comm (z.2 _) (p _) (w' _), hopt_w']

/-- For `algoAlpha hp hγ0 hγ1 hb ≤ α < γ ≤ 1`, the tightened RLT relaxation `tightenedRltStar`
is a valid lower bound on `nuStar`: `tightenedRltStar ≤ nuStar`. -/
theorem tightenedRltStar_le_nuStar [Fintype ιk] [Fintype ιn] {p : ιn → ℝ} (hp : IsProbDist p)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {b : ℕ} (hb : 1 < b) {α : ℝ}
    (hα_lo : algoAlpha hp hγ0 hγ1 hb ≤ α) (hα_hi : α < γ)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd_ri : BddBelow (rltObj p α γ '' tightenedRltFeasible p γ A B c)) :
    tightenedRltStar p α γ A B c ≤ nuStar p α γ (jointPolytope A B c) := by
  rw [nuStar_def, tightenedRltStar_def]
  refine le_csInf (hXT_ne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨u, hu, hu_val⟩ := exists_tightenedRlt_mem_eq_discRangeExp hp hγ0 hγ1 hb hα_lo hα_hi hz
  exact (csInf_le hbdd_ri ⟨u, hu, rfl⟩).trans_eq hu_val

/-- Tightened RLT VaR sandwich: for `algoAlpha hp hγ0 hγ1 hb ≤ α < γ ≤ 1`,
`rltStar ≤ tightenedRltStar ≤ varStar`. -/
theorem tightenedRltStar_sandwich_varStar [Fintype ιk] [Fintype ιn] {p : ιn → ℝ}
    (hp : IsProbDist p) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {b : ℕ} (hb : 1 < b) {α : ℝ}
    (hα_lo : algoAlpha hp hγ0 hγ1 hb ≤ α) (hα_hi : α < γ)
    {A : Matrix ιl ιk ℝ} {B : Matrix ιl ιn ℝ} {c : ιl → ℝ}
    (hXT_ne : (jointPolytope A B c).Nonempty)
    (hbdd_rlt : BddBelow (rltObj p α γ '' rltFeasible p γ A B c)) :
    rltStar p α γ A B c ≤ tightenedRltStar p α γ A B c ∧
      tightenedRltStar p α γ A B c ≤ varStar p γ (jointPolytope A B c) := by
  have hbdd_ri : BddBelow (rltObj p α γ '' tightenedRltFeasible p γ A B c) := by
    obtain ⟨bd, hbd⟩ := hbdd_rlt
    exact ⟨bd, fun _ ⟨u, hu, h⟩ ↦
      h ▸ hbd ⟨u, tightenedRltFeasible_subset_rltFeasible hp.nonneg _ _ _ _ hu, rfl⟩⟩
  have hne_ri : (tightenedRltFeasible p γ A B c).Nonempty := by
    obtain ⟨z, hz⟩ := hXT_ne
    obtain ⟨u, hu, _⟩ := exists_tightenedRlt_mem_eq_discRangeExp hp hγ0 hγ1 hb hα_lo hα_hi hz
    exact ⟨u, hu⟩
  exact ⟨rltStar_le_tightenedRltStar hp.nonneg α γ A B c hne_ri hbdd_rlt,
    (tightenedRltStar_le_nuStar hp hγ0 hγ1 hb hα_lo hα_hi hXT_ne hbdd_ri).trans_eq
      (nuStar_eq_varStar_of_algoAlpha hp hγ0 hγ1 hb hα_lo hα_hi _)⟩

end Proposition5TightenedRLT

end Papers.arxiv_2511_23175

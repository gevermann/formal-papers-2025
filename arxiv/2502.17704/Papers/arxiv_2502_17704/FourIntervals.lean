module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamal K. Dey, Tao Hou, Dmitriy Morozov,
   "Apex Representatives", arXiv:2502.17704 (v1), https://arxiv.org/abs/2502.17704. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17704.ApexCharacterization
public import Papers.arxiv_2502_17704.ConeFiltration
public import Papers.arxiv_2502_17704.Lifting

/-!
# Four Intervals: Apex Representatives from Cone Reduction

Formalization of Section 6 (`Four Intervals`, `sec:intervals`) of Tamal K. Dey, Tao Hou, and
Dmitriy Morozov, *Apex Representatives* (`arXiv:2502.17704v1`):

1. **Shared restriction and column helpers**: `superlevelRestrict` (`c ∩ K_b^{n+1}`) and column
   cone-chain shorthands `coneVCol`, `coneRCol`.
2. **Ordinary (closed-open, `sec:ordinary`)**: `ordinary_structure` (`clm:ordinary-structure`,
   for any full-rank upper-triangular decomposition `R = D * V`), `ordinary_correct`
   (`clm:ordinary-correct`), and `ordinary_correct_chooseTime`.
3. **Relative (open-closed, `sec:relative`)**: `relative_structure` (`clm:relative-structure`,
   for any full-rank upper-triangular decomposition `R = D * V`), `relative_lazy_eq`,
   `relative_correct` (`clm:relative-correct`), and `relative_correct_chooseTime`.
4. **Extended (open-open, `sec:extended-oo`)**: `extended_oo_structure`
   (`clm:extended-oo-structure`, for any full-rank upper-triangular decomposition `R = D * V`),
   `extended_oo_lazy_V_sup` (`clm:lazy-V-sup`), `extended_oo_correct_succ`,
   `extended_oo_correct_zero` (`clm:extended-oo-correct`), their `chooseTime` corollaries, and
   `extended_oo_zero_pair_impossible` (showing that in reduced cone persistence `(K̂, {ω})`, no
   degree-`0` extended `(d, b)` pair `(σ, τ̂)` with `maxTime τ < minTime σ` can exist, so
   `clm:extended-oo-correct` is non-vacuously realized in degrees `q + 1 ≥ 1`).
5. **Extended (closed-closed, `sec:extended-cc`)**: `extended_cc_structure`
   (`clm:extended-cc-structure`, for any full-rank upper-triangular decomposition `R = D * V`),
   `extended_cc_lazy_structure`, `extended_cc_correct` (`clm:extended-cc-correct`), and
   `extended_cc_correct_chooseTime`.

All results are proved under standard Lean axioms.

## Formalization Notes

In `arXiv:2502.17704v1`, the lazy-reduction claim of the extended closed-closed case writes
`τ ∈ (w_init - ∂z)` rather than `τ ∈ (w_init + ∂z)` (contrast Claim 6.10
(`clm:extended-cc-structure`) and the proof of Claim 6.13 (`clm:extended-cc-correct`)). The
formalization uses the true `+` sign `(wLazy + ∂zLazy) τ ≠ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17704

open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial

universe v u

/-! ### 1. Shared Helpers: Superlevel Chain Restriction and Cone Column Shorthands -/

section SuperlevelRestriction

variable (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R]

private theorem sum_filter_smul_single_apply {α M : Type*} [Ring M] (c : α →₀ M)
    (P : α → Prop) [DecidablePred P] (σ : α) :
    (∑ τ ∈ c.support.filter P, c τ • Finsupp.single τ (1 : M)) σ =
      if P σ then c σ else 0 := by
  classical
  rw [Finset.sum_apply']
  simp_rw [Finsupp.smul_apply, smul_eq_mul]
  split_ifs with hP
  · rw [Finset.sum_eq_single σ
      (fun τ _ hτσ ↦ by rw [Finsupp.single_eq_of_ne (Ne.symm hτσ), mul_zero])
      (fun h ↦ by
        by_cases hσ : σ ∈ c.support
        · exact absurd (Finset.mem_filter.mpr ⟨hσ, hP⟩) h
        · rw [Finsupp.notMem_support_iff.mp hσ, zero_mul])]
    rw [Finsupp.single_eq_same, mul_one]
  · refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    have hne : σ ≠ τ := fun h ↦ hP (h ▸ (Finset.mem_filter.mp hτ).2)
    rw [Finsupp.single_eq_of_ne hne, mul_zero]

/-- Restriction `c ∩ K_b^{n+1}` of a `p`-chain `c` to simplices `σ` with `b ≤ K.maxTime σ`. -/
def superlevelRestrict (b : ℤ) {p : ℕ} (c : K.Chain R p) : K.Chain R p :=
  ∑ σ ∈ c.support.filter (fun σ ↦ b ≤ K.maxTime σ), c σ • Finsupp.single σ 1

/-- Definitional unfolding of `superlevelRestrict`. -/
theorem superlevelRestrict_def (b : ℤ) {p : ℕ} (c : K.Chain R p) :
    superlevelRestrict K R b c =
      ∑ σ ∈ c.support.filter (fun σ ↦ b ≤ K.maxTime σ), c σ • Finsupp.single σ 1 := by
  rw [superlevelRestrict]

/-- Coefficient evaluation of `superlevelRestrict`. -/
@[simp] theorem superlevelRestrict_apply (b : ℤ) {p : ℕ} (c : K.Chain R p) (σ : K.Simplex p) :
    superlevelRestrict K R b c σ = if b ≤ K.maxTime σ then c σ else 0 := by
  rw [superlevelRestrict_def, sum_filter_smul_single_apply]

/-- Support of `superlevelRestrict` is contained in `c.support`. -/
theorem superlevelRestrict_support_subset (b : ℤ) {p : ℕ} (c : K.Chain R p) :
    (superlevelRestrict K R b c).support ⊆ c.support := fun σ hσ ↦ by
  rw [Finsupp.mem_support_iff, superlevelRestrict_apply] at hσ
  rw [Finsupp.mem_support_iff]
  split_ifs at hσ with h
  · exact hσ
  · exact False.elim (hσ rfl)

/-- Membership in the support of `superlevelRestrict`. -/
theorem mem_support_superlevelRestrict_iff (b : ℤ) {p : ℕ} (c : K.Chain R p) (σ : K.Simplex p) :
    σ ∈ (superlevelRestrict K R b c).support ↔ σ ∈ c.support ∧ b ≤ K.maxTime σ := by
  rw [Finsupp.mem_support_iff, superlevelRestrict_apply, Finsupp.mem_support_iff]
  split_ifs with h
  · exact ⟨fun hne ↦ ⟨hne, h⟩, fun hm ↦ hm.1⟩
  · exact ⟨fun hne ↦ absurd rfl hne, fun hm ↦ absurd hm.2 h⟩

/-- `superlevelRestrict K R b c` lies in `K.superlevelChains R b`. -/
theorem superlevelRestrict_mem_superlevelChains (b : ℤ) {p : ℕ} (c : K.Chain R p) :
    superlevelRestrict K R b c ∈ (K.superlevelChains R b).level p := by
  rw [ZigzagDeltaComplex.superlevelChains_level, Finsupp.mem_supported]
  intro σ hσ
  rw [Finset.mem_coe, mem_support_superlevelRestrict_iff] at hσ
  exact (K.mem_superlevel_iff b σ).mpr hσ.2

/-- `superlevelRestrict K R b c` equals `c` when `c` already lies in `K.superlevelChains R b`. -/
theorem superlevelRestrict_eq_self (b : ℤ) {p : ℕ} {c : K.Chain R p}
    (hc : c ∈ (K.superlevelChains R b).level p) :
    superlevelRestrict K R b c = c := by
  rw [ZigzagDeltaComplex.superlevelChains_level, Finsupp.mem_supported] at hc
  ext σ
  rw [superlevelRestrict_apply]
  by_cases hσ : σ ∈ c.support
  · exact ite_eq_left_iff.mpr fun h ↦ absurd ((K.mem_superlevel_iff b σ).mp (hc hσ)) h
  · rw [Finsupp.notMem_support_iff.mp hσ, ite_self]

private theorem sub_superlevelRestrict_mem_sublevel (b : ℤ) {p : ℕ} (c : K.Chain R p) :
    c - superlevelRestrict K R b c ∈ Finsupp.supported R R ((K.sublevel b).simplices p) := by
  refine K.mem_sublevel_chains_of_disjoint_superlevel R b p fun σ hσ hsup ↦ ?_
  have hb : b ≤ K.maxTime σ := (K.mem_superlevel_iff b σ).mp hsup
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply, superlevelRestrict_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd hb h, sub_self] at hσ
  exact hσ rfl

end SuperlevelRestriction

section ConeShorthands

variable (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F] {N : ℕ}
  (ord : ConeFiltrationOrder K N)

/-- Degree-`p` cone chain corresponding to column `j` of `coneV`. -/
def coneVCol (j : Fin N) (p : ℕ) : ConeChain K F p :=
  colToConeChain ord ((coneV K F ord).col j) p

/-- Definitional unfolding of `coneVCol`. -/
theorem coneVCol_def (j : Fin N) (p : ℕ) :
    coneVCol K F ord j p = colToConeChain ord ((coneV K F ord).col j) p := by
  rw [coneVCol]

/-- Coordinate evaluation of `coneVCol`. -/
@[simp] theorem coneVCol_apply (j : Fin N) (p : ℕ) (x : ConeSimplex K p) :
    coneVCol K F ord j p x = coneV K F ord (ord.equiv.symm ⟨p, x⟩) j := by
  rw [coneVCol_def, colToConeChain_apply, Matrix.col_apply]

/-- Degree-`p` cone chain corresponding to column `j` of `coneR`. -/
def coneRCol (j : Fin N) (p : ℕ) : ConeChain K F p :=
  colToConeChain ord ((coneR K F ord).col j) p

/-- Definitional unfolding of `coneRCol`. -/
theorem coneRCol_def (j : Fin N) (p : ℕ) :
    coneRCol K F ord j p = colToConeChain ord ((coneR K F ord).col j) p := by
  rw [coneRCol]

/-- Coordinate evaluation of `coneRCol`. -/
@[simp] theorem coneRCol_apply (j : Fin N) (p : ℕ) (x : ConeSimplex K p) :
    coneRCol K F ord j p x = coneR K F ord (ord.equiv.symm ⟨p, x⟩) j := by
  rw [coneRCol_def, colToConeChain_apply, Matrix.col_apply]

end ConeShorthands

/-! ### 2. Private Chain, Cone, and Lifting Helpers -/

section PrivateHelpers

private theorem mem_sublevelChains_of_apply_ne_zero {K : ZigzagDeltaComplex.{u}} {R : Type v}
    [Ring R] {d : ℤ} {p : ℕ} {c : K.Chain R p}
    (h : ∀ σ : K.Simplex p, c σ ≠ 0 → K.minTime σ ≤ d) :
    c ∈ (K.sublevelChains R d).level p := by
  rw [ZigzagDeltaComplex.sublevelChains_level, Finsupp.mem_supported]
  intro σ hσ
  exact (K.mem_sublevel_iff d σ).mpr (h σ (Finsupp.mem_support_iff.mp hσ))

private theorem mem_superlevelChains_of_apply_ne_zero {K : ZigzagDeltaComplex.{u}} {R : Type v}
    [Ring R] {b : ℤ} {p : ℕ} {c : K.Chain R p}
    (h : ∀ σ : K.Simplex p, c σ ≠ 0 → b ≤ K.maxTime σ) :
    c ∈ (K.superlevelChains R b).level p := by
  rw [ZigzagDeltaComplex.superlevelChains_level, Finsupp.mem_supported]
  intro σ hσ
  exact (K.mem_superlevel_iff b σ).mpr (h σ (Finsupp.mem_support_iff.mp hσ))

private theorem mem_intervalChains_iff {K : ZigzagDeltaComplex.{u}} {R : Type v} [Ring R]
    {b d : ℤ} {p : ℕ} {c : K.Chain R p} :
    c ∈ (K.intervalChains R b d).level p ↔
      c ∈ (K.superlevelChains R b).level p ∧ c ∈ (K.sublevelChains R d).level p := by
  rw [ZigzagDeltaComplex.intervalChains_level, ZigzagDeltaComplex.superlevelChains_level,
    ZigzagDeltaComplex.sublevelChains_level, Finsupp.mem_supported, Finsupp.mem_supported,
    Finsupp.mem_supported]
  exact ⟨fun h ↦ ⟨fun σ hσ ↦ (K.mem_superlevel_iff b σ).mpr
      ((K.mem_intervalSubcomplex_iff b d σ).mp (h hσ)).1,
    fun σ hσ ↦ (K.mem_sublevel_iff d σ).mpr
      ((K.mem_intervalSubcomplex_iff b d σ).mp (h hσ)).2⟩,
    fun h σ hσ ↦ (K.mem_intervalSubcomplex_iff b d σ).mpr
      ⟨(K.mem_superlevel_iff b σ).mp (h.1 hσ), (K.mem_sublevel_iff d σ).mp (h.2 hσ)⟩⟩

private theorem coneBaseOut_coneBoundary_eq (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R]
    (p : ℕ) (c : ConeChain K R (p + 1)) :
    coneBaseOut K R p (coneBoundary K R p c) =
      SemiSimplicialSet.boundary K.complex R p (coneBaseOut K R (p + 1) c) +
        coneApexOut K R p c := by
  conv_lhs => rw [← coneBasePart_add_coneApexPart K R (p + 1) c]
  rw [map_add, map_add, coneBasePart_def, LinearMap.comp_apply, coneBoundary_coneBaseIn,
    coneBaseOut_coneBaseIn, coneApexPart_succ, LinearMap.comp_apply,
    coneBaseOut_coneBoundary_coneApexIn]

private theorem coneBaseOut_coneBoundary_coneApexPart (K : ZigzagDeltaComplex.{u}) (R : Type v)
    [Ring R] (p : ℕ) (c : ConeChain K R (p + 1)) :
    coneBaseOut K R p (coneBoundary K R p (coneApexPart K R (p + 1) c)) =
      coneApexOut K R p c := by
  rw [coneBaseOut_coneBoundary_eq, coneBaseOut_coneApexPart, map_zero, zero_add,
    coneApexOut_coneApexPart]

private theorem coneBoundary_col_eq_of_mul (K : ZigzagDeltaComplex.{u}) (F : Type v) [CommRing F]
    {N : ℕ} (ord : ConeFiltrationOrder K N) {R V : Matrix (Fin N) (Fin N) F}
    (hDV : coneBoundaryMatrix K F ord * V = R) (j : Fin N) (p : ℕ) :
    coneBoundary K F p (colToConeChain ord (V.col j) (p + 1)) =
      colToConeChain ord (R.col j) p := by
  rw [coneBoundary_colToConeChain]; congr 1; ext i
  rw [Matrix.col_apply, ← congrFun (congrFun hDV i) j, Matrix.mulVec, Matrix.mul_apply]; rfl

private theorem le_of_mem_col_of_isUpperTriangular {K : ZigzagDeltaComplex.{u}} {F : Type v}
    [Ring F] {N : ℕ} (ord : ConeFiltrationOrder K N) {V : Matrix (Fin N) (Fin N) F}
    (hV_tri : V.IsUpperTriangular) {j : Fin N} {p : ℕ} {c : ConeSimplex K p}
    (hc : colToConeChain ord (V.col j) p c ≠ 0) : ord.equiv.symm ⟨p, c⟩ ≤ j := by
  rw [colToConeChain_apply, Matrix.col_apply] at hc
  exact not_lt.mp fun hlt ↦ hc (hV_tri hlt)

private theorem le_of_mem_col_of_lowPivot {K : ZigzagDeltaComplex.{u}} {F : Type v}
    [Ring F] {N : ℕ} (ord : ConeFiltrationOrder K N) {R : Matrix (Fin N) (Fin N) F}
    {i j : Fin N} (hp : AlgebraicTopology.lowPivot? (R.col j) = some i)
    {p : ℕ} {c : ConeSimplex K p}
    (hc : colToConeChain ord (R.col j) p c ≠ 0) : ord.equiv.symm ⟨p, c⟩ ≤ i := by
  rw [colToConeChain_apply, Matrix.col_apply] at hc
  exact le_of_not_gt fun hlt ↦ hc <| by
    simpa [Matrix.col_apply] using AlgebraicTopology.apply_eq_zero_of_lowPivot?_lt hp hlt

private theorem coeff_self_col_ne_zero {K : ZigzagDeltaComplex.{u}} {F : Type v}
    [Ring F] {N : ℕ} (ord : ConeFiltrationOrder K N) {V : Matrix (Fin N) (Fin N) F}
    {j : Fin N} (hVj : V j j ≠ 0) {p : ℕ} {c : ConeSimplex K p}
    (hj : ord.equiv j = ⟨p, c⟩) : colToConeChain ord (V.col j) p c ≠ 0 := by
  rw [colToConeChain_apply_eq ord _ hj, Matrix.col_apply]
  exact hVj

private theorem coeff_lowPivot_col_ne_zero {K : ZigzagDeltaComplex.{u}} {F : Type v}
    [Ring F] {N : ℕ} (ord : ConeFiltrationOrder K N) {R : Matrix (Fin N) (Fin N) F}
    {i j : Fin N} (hp : AlgebraicTopology.lowPivot? (R.col j) = some i)
    {p : ℕ} {c : ConeSimplex K p} (hi : ord.equiv i = ⟨p, c⟩) :
    colToConeChain ord (R.col j) p c ≠ 0 := by
  rw [colToConeChain_apply_eq ord _ hi, Matrix.col_apply]
  simpa [Matrix.col_apply] using AlgebraicTopology.apply_of_lowPivot?_eq_some hp

private theorem coneApexOut_col_eq_zero_of_base (K : ZigzagDeltaComplex.{u}) (F : Type v)
    [Ring F] {N : ℕ} (ord : ConeFiltrationOrder K N) {V : Matrix (Fin N) (Fin N) F}
    (hV_tri : V.IsUpperTriangular) {j : Fin N} {q : ℕ} {τ : K.Simplex (q + 1)}
    (hj : ord.equiv j = ⟨q + 1, .base τ⟩) :
    coneApexOut K F q (colToConeChain ord (V.col j) (q + 1)) = 0 := by
  ext τ'
  rw [coneApexOut_apply, Finsupp.zero_apply]
  by_contra hne
  have hle := le_of_mem_col_of_isUpperTriangular ord hV_tri hne
  exact not_lt.mpr hle (ord.base_lt_cone j _ (by rw [hj]; simp)
    (by rw [ord.equiv.apply_symm_apply]; simp))

private theorem coneApexOut_col_eq_zero_of_lowPivot_base (K : ZigzagDeltaComplex.{u})
    (F : Type v) [Ring F] {N : ℕ} (ord : ConeFiltrationOrder K N)
    {R : Matrix (Fin N) (Fin N) F} {i j : Fin N} {m : ℕ} {σ : K.Simplex (m + 1)}
    (hp : AlgebraicTopology.lowPivot? (R.col j) = some i)
    (hi : ord.equiv i = ⟨m + 1, .base σ⟩) :
    coneApexOut K F m (colToConeChain ord (R.col j) (m + 1)) = 0 := by
  ext τ'
  rw [coneApexOut_apply, Finsupp.zero_apply]
  by_contra hne
  have hle := le_of_mem_col_of_lowPivot ord hp hne
  exact not_lt.mpr hle (ord.base_lt_cone i _ (by rw [hi]; simp)
    (by rw [ord.equiv.apply_symm_apply]; simp))

private theorem boundary_coneBaseOut_col_eq_zero_of_lowPivot_base (K : ZigzagDeltaComplex.{u})
    (F : Type v) [CommRing F] {N : ℕ} (ord : ConeFiltrationOrder K N)
    {R V : Matrix (Fin N) (Fin N) F} (hDV : coneBoundaryMatrix K F ord * V = R)
    {i j : Fin N} {m : ℕ} {σ : K.Simplex (m + 1)}
    (hp : AlgebraicTopology.lowPivot? (R.col j) = some i)
    (hi : ord.equiv i = ⟨m + 1, .base σ⟩) :
    SemiSimplicialSet.boundary K.complex F m
      (coneBaseOut K F (m + 1) (colToConeChain ord (R.col j) (m + 1))) = 0 := by
  have h0 : coneBaseOut K F m (coneBoundary K F m
      (colToConeChain ord (R.col j) (m + 1))) = 0 := by
    rw [← coneBoundary_col_eq_of_mul K F ord hDV j (m + 1),
      coneBoundary_coneBoundary_apply, map_zero]
  rw [coneBaseOut_coneBoundary_eq,
    coneApexOut_col_eq_zero_of_lowPivot_base K F ord hp hi, add_zero] at h0
  exact h0

private theorem coneV_isUpperTriangular (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F]
    {N : ℕ} (ord : ConeFiltrationOrder K N) : (coneV K F ord).IsUpperTriangular := by
  rw [coneV_def]; exact AlgebraicTopology.isUpperTriangular_reduceMatrixV _

private theorem coneV_diag_ne_zero (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F]
    {N : ℕ} (ord : ConeFiltrationOrder K N) (k : Fin N) : coneV K F ord k k ≠ 0 := by
  rw [coneV_diag]; exact one_ne_zero

private theorem prismCell_vert_congr {K : ZigzagDeltaComplex.{u}} {p : ℕ} (τ : K.Simplex p)
    {t₁ t₂ : ℤ} (ht : t₁ = t₂) (hmin₁ : K.minTime τ ≤ t₁) (hmax₁ : t₁ ≤ K.maxTime τ)
    (hmin₂ : K.minTime τ ≤ t₂) (hmax₂ : t₂ ≤ K.maxTime τ) :
    PrismCell.vert τ t₁ hmin₁ hmax₁ = PrismCell.vert τ t₂ hmin₂ hmax₂ := by
  subst ht; rfl

private theorem liftCycleEasy_apply_vert_of_eq {K : ZigzagDeltaComplex.{u}} {R : Type v}
    [Ring R] {q : ℕ} (z : K.Chain R (q + 1)) (s f : ℤ) (t : K.Simplex (q + 1) → ℤ)
    (wInit : K.Chain R q) (τ : K.Simplex (q + 1)) {t₀ : ℤ} (ht : t τ = t₀)
    (htmin : min s f ≤ t₀) (htmax : t₀ ≤ max s f)
    (hmin : K.minTime τ ≤ t₀) (hmax : t₀ ≤ K.maxTime τ) :
    liftCycleEasy K R q z s f t wInit (PrismCell.vert τ t₀ hmin hmax) = z τ := by
  rw [← prismCell_vert_congr τ ht (ht ▸ hmin) (ht ▸ hmax) hmin hmax]
  exact liftCycleEasy_apply_vert_self K R q z s f t wInit τ (ht ▸ htmin) (ht ▸ htmax) _ _

private theorem liftCycleZero_apply_vert_of_eq {K : ZigzagDeltaComplex.{u}} {R : Type v}
    [Ring R] (z : K.Chain R 0) (s f : ℤ) (t : K.Simplex 0 → ℤ)
    (τ : K.Simplex 0) {t₀ : ℤ} (ht : t τ = t₀)
    (htmin : min s f ≤ t₀) (htmax : t₀ ≤ max s f)
    (hmin : K.minTime τ ≤ t₀) (hmax : t₀ ≤ K.maxTime τ) :
    liftCycleZero K R z s f t (PrismCell.vert τ t₀ hmin hmax) = z τ := by
  rw [← prismCell_vert_congr τ ht (ht ▸ hmin) (ht ▸ hmax) hmin hmax]
  exact liftCycleZero_apply_vert_self K R z s f t τ (ht ▸ htmin) (ht ▸ htmax) _ _

private theorem chooseTime_ht_alive_le {K : ZigzagDeltaComplex.{u}} {b d : ℤ} (hbd : b ≤ d)
    {p : ℕ} (τ : K.Simplex p) :
    min b d ≤ chooseTime K b d τ ∧ chooseTime K b d τ ≤ max b d →
      K.aliveAt τ (chooseTime K b d τ) := by
  rw [min_eq_left hbd, max_eq_right hbd]
  exact aliveAt_chooseTime K hbd τ

private theorem chooseTime_ht_inter_le {K : ZigzagDeltaComplex.{u}} {b d : ℤ} (hbd : b ≤ d)
    {p : ℕ} (τ : K.Simplex p) :
    min b d ≤ K.maxTime τ → K.minTime τ ≤ max b d →
      min b d ≤ chooseTime K b d τ ∧ chooseTime K b d τ ≤ max b d := by
  rw [min_eq_left hbd, max_eq_right hbd]
  intro h1 h2
  exact (chooseTime_mem_iff K hbd τ).mpr ⟨h1, h2⟩

private theorem chooseTime_ht_alive_ge {K : ZigzagDeltaComplex.{u}} {b d : ℤ} (hbd : b ≤ d)
    {p : ℕ} (τ : K.Simplex p) :
    min d b ≤ chooseTime K b d τ ∧ chooseTime K b d τ ≤ max d b →
      K.aliveAt τ (chooseTime K b d τ) := by
  rw [min_eq_right hbd, max_eq_left hbd]
  exact aliveAt_chooseTime K hbd τ

private theorem chooseTime_ht_inter_ge {K : ZigzagDeltaComplex.{u}} {b d : ℤ} (hbd : b ≤ d)
    {p : ℕ} (τ : K.Simplex p) :
    min d b ≤ K.maxTime τ → K.minTime τ ≤ max d b →
      min d b ≤ chooseTime K b d τ ∧ chooseTime K b d τ ≤ max d b := by
  rw [min_eq_right hbd, max_eq_left hbd]
  intro h1 h2
  exact (chooseTime_mem_iff K hbd τ).mpr ⟨h1, h2⟩

end PrivateHelpers

/-! ### 3. Ordinary (Closed-Open) Interval (`sec:ordinary`) -/

section Ordinary

/-- Structural properties of the ordinary (closed-open) representative `z = V[τ]` for any
full-rank upper-triangular decomposition `R = D * V` (`clm:ordinary-structure`):
`[z] ∈ H_{q+1}(K(b, d])`, `τ ∈ z`, `∂z = R[τ]`, and `σ ∈ ∂z`. -/
theorem ordinary_structure (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) (R V : Matrix (Fin N) (Fin N) F)
    (hDV : coneBoundaryMatrix K F ord * V = R)
    (hV_tri : V.IsUpperTriangular) (hV_diag : ∀ k : Fin N, V k k ≠ 0)
    {i j : Fin N} {q : ℕ} {σ : K.Simplex q} {τ : K.Simplex (q + 1)}
    (hp : AlgebraicTopology.lowPivot? (R.col j) = some i)
    (hi : ord.equiv i = ⟨q, .base σ⟩) (hj : ord.equiv j = ⟨q + 1, .base τ⟩) :
    let b := K.minTime σ
    let d := K.minTime τ
    let z := coneBaseOut K F (q + 1) (colToConeChain ord (V.col j) (q + 1))
    K.IsBaseRelCycleOC F b d (q + 1) z ∧
      z τ ≠ 0 ∧
      SemiSimplicialSet.boundary K.complex F q z =
        coneBaseOut K F q (colToConeChain ord (R.col j) q) ∧
      (SemiSimplicialSet.boundary K.complex F q z) σ ≠ 0 := by
  dsimp only
  set vCol := colToConeChain ord (V.col j) (q + 1)
  set rCol := colToConeChain ord (R.col j) q
  set z := coneBaseOut K F (q + 1) vCol
  have hbdry : SemiSimplicialSet.boundary K.complex F q z = coneBaseOut K F q rCol := by
    have h1 : coneBaseOut K F q rCol = coneBaseOut K F q (coneBoundary K F q vCol) := by
      rw [coneBoundary_col_eq_of_mul K F ord hDV j q]
    rw [h1, coneBaseOut_coneBoundary_eq,
      coneApexOut_col_eq_zero_of_base K F ord hV_tri hj, add_zero]
  have hz_sub : z ∈ (K.sublevelChains F (K.minTime τ)).level (q + 1) := by
    refine mem_sublevelChains_of_apply_ne_zero fun τ' hτ' ↦ ?_
    rw [coneBaseOut_apply] at hτ'
    exact minTime_le_of_base_le ord (ord.equiv.apply_symm_apply _) hj
      (le_of_mem_col_of_isUpperTriangular ord hV_tri hτ')
  have hdz_sub : SemiSimplicialSet.boundary K.complex F q z ∈
      (K.sublevelChains F (K.minTime σ)).level q := by
    rw [hbdry]
    refine mem_sublevelChains_of_apply_ne_zero fun σ' hσ' ↦ ?_
    rw [coneBaseOut_apply] at hσ'
    exact minTime_le_of_base_le ord (ord.equiv.apply_symm_apply _) hi
      (le_of_mem_col_of_lowPivot ord hp hσ')
  have hrel : K.IsBaseRelCycleOC F (K.minTime σ) (K.minTime τ) (q + 1) z := by
    rw [ZigzagDeltaComplex.isBaseRelCycleOC_iff, ChainSubcomplex.isRelCycle_iff_succ,
      SemiSimplicialSet.chainComplex_d]
    exact ⟨hz_sub, hdz_sub⟩
  have hτ : z τ ≠ 0 := by
    rw [coneBaseOut_apply]
    exact coeff_self_col_ne_zero ord (hV_diag j) hj
  have hσ : (SemiSimplicialSet.boundary K.complex F q z) σ ≠ 0 := by
    rw [hbdry, coneBaseOut_apply]
    exact coeff_lowPivot_col_ne_zero ord hp hi
  exact ⟨hrel, hτ, hbdry, hσ⟩

/-- Lifting `z = V[τ]` along `(d, b)` with `wInit = 0` produces an apex representative in
`H_{q+1}(K̄(b, d])` (`clm:ordinary-correct`). -/
theorem ordinary_correct (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) {i j : Fin N} {q : ℕ}
    {σ : K.Simplex q} {τ : K.Simplex (q + 1)}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hi : ord.equiv i = ⟨q, .base σ⟩) (hj : ord.equiv j = ⟨q + 1, .base τ⟩)
    (hbd : K.minTime σ < K.minTime τ) (t : K.Simplex (q + 1) → ℤ)
    (ht_alive : let b := K.minTime σ; let d := K.minTime τ
      let z := coneBaseOut K F (q + 1) (colToConeChain ord ((coneV K F ord).col j) (q + 1))
      ∀ τ' ∈ z.support, min d b ≤ t τ' ∧ t τ' ≤ max d b → K.aliveAt τ' (t τ'))
    (ht_inter : let b := K.minTime σ; let d := K.minTime τ
      let z := coneBaseOut K F (q + 1) (colToConeChain ord ((coneV K F ord).col j) (q + 1))
      ∀ τ' ∈ z.support, min d b ≤ K.maxTime τ' → K.minTime τ' ≤ max d b →
        min d b ≤ t τ' ∧ t τ' ≤ max d b) :
    let b := K.minTime σ
    let d := K.minTime τ
    let z := coneBaseOut K F (q + 1) (colToConeChain ord ((coneV K F ord).col j) (q + 1))
    IsApexRepOC K F b d hbd (q + 1) (liftCycle K F q z d b t 0) := by
  dsimp only at ht_alive ht_inter ⊢
  set b := K.minTime σ
  set d := K.minTime τ
  set z := coneBaseOut K F (q + 1) (colToConeChain ord ((coneV K F ord).col j) (q + 1))
  obtain ⟨hz_oc, hτ_ne, _, hσ_ne⟩ := ordinary_structure K F ord (coneR K F ord) (coneV K F ord)
    (coneBoundaryMatrix_mul_coneV_eq_coneR K F ord) (coneV_isUpperTriangular K F ord)
    (coneV_diag_ne_zero K F ord) hp hi hj
  rw [← liftCycleEasy_eq_liftCycle]
  have hpz := liftCycleEasy_isRelCycle_OC K F hbd.le hz_oc ht_alive ht_inter
  have hbd_pz := prismBoundary_liftCycleEasy_OC K F hbd.le hz_oc ht_alive ht_inter
  have hbd_eq : prismBoundary K F q (liftCycleEasy K F q z d b t 0) =
      vertLift K F b q (SemiSimplicialSet.boundary K.complex F q (zRestrict K F z t d b)) -
        vertLift K F d q 0 := by
    rw [hbd_pz, map_zero, sub_zero]
  have hσ_min : K.minTime σ ≤ b := le_rfl
  have hσ_max : b ≤ K.maxTime σ := (K.minTime_lt_maxTime σ).le
  have hσ_pz : (prismBoundary K F q (liftCycleEasy K F q z d b t 0))
      (PrismCell.vert σ b hσ_min hσ_max) ≠ 0 := by
    rw [prismBoundary_liftCycleEasy_apply_vert_finish K F hbd.ne.symm hbd_eq σ hσ_min hσ_max]
    have hres := boundary_zRestrict_apply_eq_of_minTime_ge K F (x := d) (y := b)
      (by rw [min_eq_right hbd.le])
      (by rw [max_eq_left hbd.le]; exact ((ZigzagDeltaComplex.isBaseRelCycleOC_iff K F b d
        (q + 1) z).mp hz_oc).mem) ht_inter
    rwa [hres]
  have hτ_min : K.minTime τ ≤ d := le_rfl
  have hτ_max : d ≤ K.maxTime τ := (K.minTime_lt_maxTime τ).le
  have htτ_mem : min d b ≤ t τ ∧ t τ ≤ max d b := by
    apply ht_inter τ (Finsupp.mem_support_iff.mpr hτ_ne)
    · rw [min_eq_right hbd.le]; exact hbd.le.trans hτ_max
    · rw [max_eq_left hbd.le]
  have htτ_eq : t τ = d := by
    have ha := (K.aliveAt_iff τ (t τ)).mp (ht_alive τ (Finsupp.mem_support_iff.mpr hτ_ne) htτ_mem)
    rw [min_eq_right hbd.le, max_eq_left hbd.le] at htτ_mem
    exact le_antisymm htτ_mem.2 ha.1
  have hτ_pz : liftCycleEasy K F q z d b t 0 (PrismCell.vert τ d hτ_min hτ_max) ≠ 0 := by
    rw [liftCycleEasy_apply_vert_of_eq z d b t 0 τ htτ_eq
      (by rw [min_eq_right hbd.le]; exact hbd.le) (by rw [max_eq_left hbd.le]) hτ_min hτ_max]
    exact hτ_ne
  exact apex_representatives_OC K F hbd hpz rfl hτ_pz rfl hσ_pz

/-- Canonical `chooseTime` instantiation of `ordinary_correct` (`clm:ordinary-correct`). -/
theorem ordinary_correct_chooseTime (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) {i j : Fin N} {q : ℕ}
    {σ : K.Simplex q} {τ : K.Simplex (q + 1)}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hi : ord.equiv i = ⟨q, .base σ⟩) (hj : ord.equiv j = ⟨q + 1, .base τ⟩)
    (hbd : K.minTime σ < K.minTime τ) :
    let b := K.minTime σ
    let d := K.minTime τ
    let z := coneBaseOut K F (q + 1) (colToConeChain ord ((coneV K F ord).col j) (q + 1))
    IsApexRepOC K F b d hbd (q + 1) (liftCycle K F q z d b (chooseTime K b d) 0) :=
  ordinary_correct K F ord hp hi hj hbd (chooseTime K (K.minTime σ) (K.minTime τ))
    (fun τ' _ h ↦ chooseTime_ht_alive_ge hbd.le τ' h)
    (fun τ' _ h1 h2 ↦ chooseTime_ht_inter_ge hbd.le τ' h1 h2)

end Ordinary

/-! ### 4. Relative (Open-Closed) Interval (`sec:relative`) -/

section Relative

/-- Structural properties of the relative (open-closed) representative
`z = (∂(V[τ̂] ∩ (K̂ - K))) ∩ K` for any full-rank upper-triangular decomposition `R = D * V`
(`clm:relative-structure`): `[z] ∈ H_{q+1}(K[b, d))`, `τ ∈ z`, and `σ ∈ ∂z`. -/
theorem relative_structure (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) (R V : Matrix (Fin N) (Fin N) F)
    (hDV : coneBoundaryMatrix K F ord * V = R)
    (hV_tri : V.IsUpperTriangular) (hV_diag : ∀ k : Fin N, V k k ≠ 0)
    {i j : Fin N} {q : ℕ} {σ : K.Simplex q} {τ : K.Simplex (q + 1)}
    (hp : AlgebraicTopology.lowPivot? (R.col j) = some i)
    (hi : ord.equiv i = ⟨q + 1, .cone σ⟩) (hj : ord.equiv j = ⟨q + 2, .cone τ⟩) :
    let d := K.maxTime σ
    let b := K.maxTime τ
    let γ := coneApexPart K F (q + 2) (colToConeChain ord (V.col j) (q + 2))
    let z := coneBaseOut K F (q + 1) (coneBoundary K F (q + 1) γ)
    K.IsBaseRelCycleCO F b d (q + 1) z ∧
      z τ ≠ 0 ∧
      (SemiSimplicialSet.boundary K.complex F q z) σ ≠ 0 := by
  dsimp only
  set vCol := colToConeChain ord (V.col j) (q + 2)
  set rCol := colToConeChain ord (R.col j) (q + 1)
  set γ := coneApexPart K F (q + 2) vCol
  set z := coneBaseOut K F (q + 1) (coneBoundary K F (q + 1) γ)
  have hz_eq : z = coneApexOut K F (q + 1) vCol :=
    coneBaseOut_coneBoundary_coneApexPart K F (q + 1) vCol
  have hdz_eq : SemiSimplicialSet.boundary K.complex F q z = - coneApexOut K F q rCol := by
    have h0 : coneBaseOut K F q (coneBoundary K F q (coneBoundary K F (q + 1) γ)) = 0 := by
      rw [coneBoundary_coneBoundary_apply, map_zero]
    rw [coneBaseOut_coneBoundary_eq] at h0
    have hcone : coneApexOut K F q (coneBoundary K F (q + 1) γ) = coneApexOut K F q rCol := by
      have hsplit : coneBoundary K F (q + 1) vCol =
          coneBoundary K F (q + 1) (coneBasePart K F (q + 2) vCol) +
            coneBoundary K F (q + 1) γ := by
        rw [← map_add, coneBasePart_add_coneApexPart]
      have hr : rCol = coneBoundary K F (q + 1) vCol :=
        (coneBoundary_col_eq_of_mul K F ord hDV j (q + 1)).symm
      rw [hr, hsplit, map_add, coneApexOut_coneBoundary_coneBasePart, zero_add]
    rw [hcone] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hz_sup : z ∈ (K.superlevelChains F (K.maxTime τ)).level (q + 1) := by
    refine mem_superlevelChains_of_apply_ne_zero fun τ' hτ' ↦ ?_
    rw [hz_eq, coneApexOut_apply] at hτ'
    exact maxTime_ge_of_cone_le ord (ord.equiv.apply_symm_apply _) hj
      (le_of_mem_col_of_isUpperTriangular ord hV_tri hτ')
  have hdz_sup : SemiSimplicialSet.boundary K.complex F q z ∈
      (K.superlevelChains F (K.maxTime σ)).level q := by
    refine mem_superlevelChains_of_apply_ne_zero fun σ' hσ' ↦ ?_
    rw [hdz_eq, Finsupp.neg_apply, neg_ne_zero, coneApexOut_apply] at hσ'
    exact maxTime_ge_of_cone_le ord (ord.equiv.apply_symm_apply _) hi
      (le_of_mem_col_of_lowPivot ord hp hσ')
  have hrel : K.IsBaseRelCycleCO F (K.maxTime τ) (K.maxTime σ) (q + 1) z := by
    rw [ZigzagDeltaComplex.isBaseRelCycleCO_iff, ChainSubcomplex.isRelCycle_iff_succ,
      SemiSimplicialSet.chainComplex_d]
    exact ⟨hz_sup, hdz_sup⟩
  have hτ : z τ ≠ 0 := by
    rw [hz_eq, coneApexOut_apply]
    exact coeff_self_col_ne_zero ord (hV_diag j) hj
  have hσ : (SemiSimplicialSet.boundary K.complex F q z) σ ≠ 0 := by
    rw [hdz_eq, Finsupp.neg_apply, neg_ne_zero, coneApexOut_apply]
    exact coeff_lowPivot_col_ne_zero ord hp hi
  exact ⟨hrel, hτ, hσ⟩

/-- Under lazy reduction, `V[τ̂]` consists solely of cone simplices, so
`γ = V[τ̂]` and `z = R[τ̂] ∩ K` (`sec:relative`, Remark). -/
theorem relative_lazy_eq (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) {i j : Fin N} {q : ℕ}
    {σ : K.Simplex q} {τ : K.Simplex (q + 1)}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hi : ord.equiv i = ⟨q + 1, .cone σ⟩) (hj : ord.equiv j = ⟨q + 2, .cone τ⟩) :
    let vCol := colToConeChain ord ((coneV K F ord).col j) (q + 2)
    let γ := coneApexPart K F (q + 2) vCol
    let z := coneBaseOut K F (q + 1) (coneBoundary K F (q + 1) γ)
    γ = vCol ∧
      z = coneBaseOut K F (q + 1) (colToConeChain ord ((coneR K F ord).col j) (q + 1)) := by
  dsimp only
  set vCol := colToConeChain ord ((coneV K F ord).col j) (q + 2)
  have hbase0 : coneBasePart K F (q + 2) vCol = 0 := by
    rw [coneBasePart_def, LinearMap.comp_apply, coneBaseOut_V_col_cone_only K F ord hp hi hj,
      map_zero]
  have hγ : coneApexPart K F (q + 2) vCol = vCol := by
    have hsum := coneBasePart_add_coneApexPart K F (q + 2) vCol
    rwa [hbase0, zero_add] at hsum
  refine ⟨hγ, ?_⟩
  rw [hγ, coneBoundary_V_col_eq_R_col K F ord j (q + 1)]

/-- Lifting `zLazy = R[τ̂] ∩ K` along `(b, d)` with `wInit = 0` produces an apex representative in
`H_{q+1}(K̄[b, d))` (`clm:relative-correct`). -/
theorem relative_correct (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) {i j : Fin N} {q : ℕ}
    {σ : K.Simplex q} {τ : K.Simplex (q + 1)}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hi : ord.equiv i = ⟨q + 1, .cone σ⟩) (hj : ord.equiv j = ⟨q + 2, .cone τ⟩)
    (hbd : K.maxTime τ < K.maxTime σ) (t : K.Simplex (q + 1) → ℤ)
    (ht_alive : let b := K.maxTime τ; let d := K.maxTime σ
      let zLazy := coneBaseOut K F (q + 1) (colToConeChain ord ((coneR K F ord).col j) (q + 1))
      ∀ τ' ∈ zLazy.support, min b d ≤ t τ' ∧ t τ' ≤ max b d → K.aliveAt τ' (t τ'))
    (ht_inter : let b := K.maxTime τ; let d := K.maxTime σ
      let zLazy := coneBaseOut K F (q + 1) (colToConeChain ord ((coneR K F ord).col j) (q + 1))
      ∀ τ' ∈ zLazy.support, min b d ≤ K.maxTime τ' → K.minTime τ' ≤ max b d →
        min b d ≤ t τ' ∧ t τ' ≤ max b d) :
    let b := K.maxTime τ
    let d := K.maxTime σ
    let zLazy := coneBaseOut K F (q + 1) (colToConeChain ord ((coneR K F ord).col j) (q + 1))
    IsApexRepCO K F b d hbd (q + 1) (liftCycle K F q zLazy b d t 0) := by
  dsimp only at ht_alive ht_inter ⊢
  set b := K.maxTime τ
  set d := K.maxTime σ
  set zLazy := coneBaseOut K F (q + 1) (colToConeChain ord ((coneR K F ord).col j) (q + 1))
  obtain ⟨hz_co, hτ_ne, hσ_ne⟩ := relative_structure K F ord (coneR K F ord) (coneV K F ord)
    (coneBoundaryMatrix_mul_coneV_eq_coneR K F ord) (coneV_isUpperTriangular K F ord)
    (coneV_diag_ne_zero K F ord) hp hi hj
  obtain ⟨_, hz_eq⟩ := relative_lazy_eq K F ord hp hi hj
  rw [hz_eq] at hz_co hτ_ne hσ_ne
  rw [← liftCycleEasy_eq_liftCycle]
  have hpz := liftCycleEasy_isRelCycle_CO K F hbd.le hz_co ht_alive ht_inter
  have hbd_pz := prismBoundary_liftCycleEasy_CO K F hbd.le hz_co ht_alive ht_inter
  have hbd_eq : prismBoundary K F q (liftCycleEasy K F q zLazy b d t 0) =
      vertLift K F d q (SemiSimplicialSet.boundary K.complex F q (zRestrict K F zLazy t b d)) -
        vertLift K F b q 0 := by
    rw [hbd_pz, map_zero, sub_zero]
  have hσ_min : K.minTime σ ≤ d := (K.minTime_lt_maxTime σ).le
  have hσ_max : d ≤ K.maxTime σ := le_rfl
  have hσ_pz : (prismBoundary K F q (liftCycleEasy K F q zLazy b d t 0))
      (PrismCell.vert σ d hσ_min hσ_max) ≠ 0 := by
    rw [prismBoundary_liftCycleEasy_apply_vert_finish K F hbd.ne hbd_eq σ hσ_min hσ_max]
    have hres := boundary_zRestrict_apply_eq_of_maxTime_le K F (x := b) (y := d)
      (by rw [max_eq_right hbd.le])
      (by rw [min_eq_left hbd.le]; exact ((ZigzagDeltaComplex.isBaseRelCycleCO_iff K F b d
        (q + 1) zLazy).mp hz_co).mem) ht_inter
    rwa [hres]
  have hτ_min : K.minTime τ ≤ b := (K.minTime_lt_maxTime τ).le
  have hτ_max : b ≤ K.maxTime τ := le_rfl
  have htτ_mem : min b d ≤ t τ ∧ t τ ≤ max b d := by
    apply ht_inter τ (Finsupp.mem_support_iff.mpr hτ_ne)
    · rw [min_eq_left hbd.le]
    · rw [max_eq_right hbd.le]; exact hτ_min.trans hbd.le
  have htτ_eq : t τ = b := by
    have ha := (K.aliveAt_iff τ (t τ)).mp (ht_alive τ (Finsupp.mem_support_iff.mpr hτ_ne) htτ_mem)
    rw [min_eq_left hbd.le, max_eq_right hbd.le] at htτ_mem
    exact le_antisymm ha.2 htτ_mem.1
  have hτ_pz : liftCycleEasy K F q zLazy b d t 0 (PrismCell.vert τ b hτ_min hτ_max) ≠ 0 := by
    rw [liftCycleEasy_apply_vert_of_eq zLazy b d t 0 τ htτ_eq
      (by rw [min_eq_left hbd.le]) (by rw [max_eq_right hbd.le]; exact hbd.le) hτ_min hτ_max]
    exact hτ_ne
  exact apex_representatives_CO K F hbd hpz rfl hτ_pz rfl hσ_pz

/-- Canonical `chooseTime` instantiation of `relative_correct` (`clm:relative-correct`). -/
theorem relative_correct_chooseTime (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) {i j : Fin N} {q : ℕ}
    {σ : K.Simplex q} {τ : K.Simplex (q + 1)}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hi : ord.equiv i = ⟨q + 1, .cone σ⟩) (hj : ord.equiv j = ⟨q + 2, .cone τ⟩)
    (hbd : K.maxTime τ < K.maxTime σ) :
    let b := K.maxTime τ
    let d := K.maxTime σ
    let zLazy := coneBaseOut K F (q + 1) (colToConeChain ord ((coneR K F ord).col j) (q + 1))
    IsApexRepCO K F b d hbd (q + 1) (liftCycle K F q zLazy b d (chooseTime K b d) 0) :=
  relative_correct K F ord hp hi hj hbd (chooseTime K (K.maxTime τ) (K.maxTime σ))
    (fun τ' _ h ↦ chooseTime_ht_alive_le hbd.le τ' h)
    (fun τ' _ h1 h2 ↦ chooseTime_ht_inter_le hbd.le τ' h1 h2)

end Relative

/-! ### 5. Extended (Open-Open) Interval (`sec:extended-oo`) -/

section ExtendedOO

/-- Structural properties of the extended (open-open) representative
`z = ∂(V[τ̂] ∩ (K̂ - K) + V[τ̂] ∩ K_b^{n+1})` for any full-rank upper-triangular decomposition
`R = D * V` (`clm:extended-oo-structure`): for every degree `p : ℕ`, `[z] ∈ H_p(K[b, d])`,
`σ ∈ z`, and `τ ∈ z`. -/
theorem extended_oo_structure (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) (R V : Matrix (Fin N) (Fin N) F)
    (hDV : coneBoundaryMatrix K F ord * V = R)
    (hV_tri : V.IsUpperTriangular) (hV_diag : ∀ k : Fin N, V k k ≠ 0)
    {i j : Fin N} {p : ℕ} {σ : K.Simplex p} {τ : K.Simplex p}
    (hp : AlgebraicTopology.lowPivot? (R.col j) = some i)
    (hi : ord.equiv i = ⟨p, .base σ⟩) (hj : ord.equiv j = ⟨p + 1, .cone τ⟩)
    (hbd : K.maxTime τ < K.minTime σ) :
    let d := K.minTime σ
    let b := K.maxTime τ
    let vCol := colToConeChain ord (V.col j) (p + 1)
    let γ := coneApexPart K F (p + 1) vCol
    let β := coneBaseIn K F (p + 1) (superlevelRestrict K F b (coneBaseOut K F (p + 1) vCol))
    let c := γ + β
    let z := coneBaseOut K F p (coneBoundary K F p c)
    K.IsBaseRelCycleCC F b d p z ∧ z σ ≠ 0 ∧ z τ ≠ 0 := by
  dsimp only
  set d := K.minTime σ
  set b := K.maxTime τ
  set vCol := colToConeChain ord (V.col j) (p + 1)
  set rCol := colToConeChain ord (R.col j) p
  set γ := coneApexPart K F (p + 1) vCol
  set β₀ := superlevelRestrict K F b (coneBaseOut K F (p + 1) vCol)
  set α₀ := coneBaseOut K F (p + 1) vCol - β₀
  set c := γ + coneBaseIn K F (p + 1) β₀
  set z := coneBaseOut K F p (coneBoundary K F p c)
  have hα₀_sub : α₀ ∈ Finsupp.supported F F ((K.sublevel b).simplices (p + 1)) :=
    sub_superlevelRestrict_mem_sublevel K F b (coneBaseOut K F (p + 1) vCol)
  have hdα₀_sub : SemiSimplicialSet.boundary K.complex F p α₀ ∈
      Finsupp.supported F F ((K.sublevel (b - 1)).simplices p) :=
    K.boundary_mem_sublevel_sub_one F b p hα₀_sub
  have hz_eq1 : z = coneBaseOut K F p rCol - SemiSimplicialSet.boundary K.complex F p α₀ := by
    have hv : vCol = c + coneBaseIn K F (p + 1) α₀ := by
      have hsum : β₀ + α₀ = coneBaseOut K F (p + 1) vCol := add_sub_cancel _ _
      calc
        vCol = coneBasePart K F (p + 1) vCol + γ :=
          (coneBasePart_add_coneApexPart K F (p + 1) vCol).symm
        _ = coneBaseIn K F (p + 1) (β₀ + α₀) + γ := by
          rw [coneBasePart_def, LinearMap.comp_apply, hsum]
        _ = c + coneBaseIn K F (p + 1) α₀ := by
          rw [map_add]; dsimp only [c]; abel
    have hr_col : rCol = coneBoundary K F p vCol :=
      (coneBoundary_col_eq_of_mul K F ord hDV j p).symm
    have hr : coneBaseOut K F p rCol = z + SemiSimplicialSet.boundary K.complex F p α₀ := by
      rw [hr_col, hv, map_add, map_add, coneBoundary_coneBaseIn, coneBaseOut_coneBaseIn]
    exact eq_sub_of_add_eq hr.symm
  have hz_eq2 : z = coneApexOut K F p vCol + SemiSimplicialSet.boundary K.complex F p β₀ := by
    dsimp only [z, c]
    rw [map_add, map_add, coneBaseOut_coneBoundary_coneApexPart, coneBoundary_coneBaseIn,
      coneBaseOut_coneBaseIn]
  have hz_sub : z ∈ (K.sublevelChains F d).level p := by
    rw [hz_eq1]
    refine sub_mem (mem_sublevelChains_of_apply_ne_zero fun σ' hσ' ↦ ?_) ?_
    · rw [coneBaseOut_apply] at hσ'
      exact minTime_le_of_base_le ord (ord.equiv.apply_symm_apply _) hi
        (le_of_mem_col_of_lowPivot ord hp hσ')
    · rw [ZigzagDeltaComplex.sublevelChains_level]
      exact Finsupp.supported_mono (K.sublevel_mono (by omega : b - 1 ≤ d) p) hdα₀_sub
  have hz_sup : z ∈ (K.superlevelChains F b).level p := by
    rw [hz_eq2]
    refine add_mem (mem_superlevelChains_of_apply_ne_zero fun τ' hτ' ↦ ?_) ?_
    · rw [coneApexOut_apply] at hτ'
      exact maxTime_ge_of_cone_le ord (ord.equiv.apply_symm_apply _) hj
        (le_of_mem_col_of_isUpperTriangular ord hV_tri hτ')
    · rw [ZigzagDeltaComplex.superlevelChains_level]
      apply K.boundary_mem_superlevel F b p
      rw [← ZigzagDeltaComplex.superlevelChains_level]
      exact superlevelRestrict_mem_superlevelChains K F b _
  have hz_int : z ∈ (K.intervalChains F b d).level p :=
    mem_intervalChains_iff.mpr ⟨hz_sup, hz_sub⟩
  have hrel : K.IsBaseRelCycleCC F b d p z := by
    rw [ZigzagDeltaComplex.isBaseRelCycleCC_iff]
    cases p with
    | zero =>
        rw [ChainSubcomplex.isRelCycle_zero_iff]
        exact hz_int
    | succ q =>
        rw [ChainSubcomplex.isRelCycle_iff_succ, ChainSubcomplex.level_bot, Submodule.mem_bot,
          SemiSimplicialSet.chainComplex_d]
        refine ⟨hz_int, ?_⟩
        change SemiSimplicialSet.boundary K.complex F q z = 0
        rw [hz_eq1, map_sub,
          boundary_coneBaseOut_col_eq_zero_of_lowPivot_base K F ord hDV hp hi,
          SemiSimplicialSet.boundary_boundary_apply, sub_zero]
  have hσ : z σ ≠ 0 := by
    rw [hz_eq1, Finsupp.sub_apply]
    have hdα₀_σ : SemiSimplicialSet.boundary K.complex F p α₀ σ = 0 := by
      by_contra hne
      have hle : K.minTime σ ≤ b - 1 := by
        simpa [ZigzagDeltaComplex.mem_sublevel_iff] using
          hdα₀_sub (Finsupp.mem_support_iff.mpr hne)
      omega
    rw [hdα₀_σ, sub_zero, coneBaseOut_apply]
    exact coeff_lowPivot_col_ne_zero ord hp hi
  have hτ : z τ ≠ 0 := by
    rw [hz_eq2, Finsupp.add_apply]
    have hdβ₀_τ : SemiSimplicialSet.boundary K.complex F p β₀ τ = 0 := by
      by_contra hne
      have hsup_add : SemiSimplicialSet.boundary K.complex F p β₀ ∈
          Finsupp.supported F F ((K.superlevel (b + 1)).simplices p) := by
        apply K.boundary_mem_superlevel_add_one F b p
        rw [← ZigzagDeltaComplex.superlevelChains_level]
        exact superlevelRestrict_mem_superlevelChains K F b _
      have hge : b + 1 ≤ K.maxTime τ := by
        simpa [ZigzagDeltaComplex.mem_superlevel_iff] using
          hsup_add (Finsupp.mem_support_iff.mpr hne)
      omega
    rw [hdβ₀_τ, add_zero, coneApexOut_apply]
    exact coeff_self_col_ne_zero ord (hV_diag j) hj
  exact ⟨hrel, hσ, hτ⟩

/-- Under lazy reduction, every base simplex in `V[τ̂]` lies in `K_b^{n+1}`, so `c = V[τ̂]` and
`z = R[τ̂] ∩ K` (`clm:lazy-V-sup`). -/
theorem extended_oo_lazy_V_sup (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) {i j : Fin N} {p : ℕ}
    {σ : K.Simplex p} {τ : K.Simplex p}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hi : ord.equiv i = ⟨p, .base σ⟩) (hj : ord.equiv j = ⟨p + 1, .cone τ⟩)
    (hbd : K.maxTime τ < K.minTime σ) :
    let b := K.maxTime τ
    let vCol := colToConeChain ord ((coneV K F ord).col j) (p + 1)
    let γ := coneApexPart K F (p + 1) vCol
    let β := coneBaseIn K F (p + 1) (superlevelRestrict K F b (coneBaseOut K F (p + 1) vCol))
    let c := γ + β
    let z := coneBaseOut K F p (coneBoundary K F p c)
    coneBaseOut K F (p + 1) vCol ∈ (K.superlevelChains F b).level (p + 1) ∧
      c = vCol ∧
      z = coneBaseOut K F p (colToConeChain ord ((coneR K F ord).col j) p) := by
  dsimp only
  set b := K.maxTime τ
  set vCol := colToConeChain ord ((coneV K F ord).col j) (p + 1)
  have hsup : coneBaseOut K F (p + 1) vCol ∈ (K.superlevelChains F b).level (p + 1) := by
    refine mem_superlevelChains_of_apply_ne_zero fun τ' hτ' ↦ ?_
    have hmin := coneBaseOut_V_col_lazy_subset K F ord hp hi hj hτ'
    have hlt := K.minTime_lt_maxTime τ'
    omega
  have hc : coneApexPart K F (p + 1) vCol +
      coneBaseIn K F (p + 1) (superlevelRestrict K F b (coneBaseOut K F (p + 1) vCol)) = vCol := by
    rw [superlevelRestrict_eq_self K F b hsup, ← LinearMap.comp_apply, ← coneBasePart_def,
      add_comm (coneApexPart K F (p + 1) vCol), coneBasePart_add_coneApexPart]
  refine ⟨hsup, hc, ?_⟩
  rw [hc, coneBoundary_V_col_eq_R_col K F ord j p]

/-- Lifting `zLazy = R[τ̂] ∩ K` in successor degree `q + 1` along `(d, b)` with `wInit = 0`
produces an apex representative in `H_{q+1}(K̄[b, d])` (`clm:extended-oo-correct`). -/
theorem extended_oo_correct_succ (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) {i j : Fin N} {q : ℕ}
    {σ : K.Simplex (q + 1)} {τ : K.Simplex (q + 1)}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hi : ord.equiv i = ⟨q + 1, .base σ⟩) (hj : ord.equiv j = ⟨q + 2, .cone τ⟩)
    (hbd : K.maxTime τ < K.minTime σ) (t : K.Simplex (q + 1) → ℤ)
    (ht_alive : let d := K.minTime σ; let b := K.maxTime τ
      let zLazy := coneBaseOut K F (q + 1) (colToConeChain ord ((coneR K F ord).col j) (q + 1))
      ∀ τ' ∈ zLazy.support, min d b ≤ t τ' ∧ t τ' ≤ max d b → K.aliveAt τ' (t τ'))
    (ht_inter : let d := K.minTime σ; let b := K.maxTime τ
      let zLazy := coneBaseOut K F (q + 1) (colToConeChain ord ((coneR K F ord).col j) (q + 1))
      ∀ τ' ∈ zLazy.support, min d b ≤ K.maxTime τ' → K.minTime τ' ≤ max d b →
        min d b ≤ t τ' ∧ t τ' ≤ max d b) :
    let d := K.minTime σ
    let b := K.maxTime τ
    let zLazy := coneBaseOut K F (q + 1) (colToConeChain ord ((coneR K F ord).col j) (q + 1))
    IsApexRepCC K F b d (q + 1) (liftCycle K F q zLazy d b t 0) := by
  dsimp only at ht_alive ht_inter ⊢
  set d := K.minTime σ
  set b := K.maxTime τ
  set zLazy := coneBaseOut K F (q + 1) (colToConeChain ord ((coneR K F ord).col j) (q + 1))
  obtain ⟨hz_cc, hσ_ne, hτ_ne⟩ := extended_oo_structure K F ord (coneR K F ord) (coneV K F ord)
    (coneBoundaryMatrix_mul_coneV_eq_coneR K F ord) (coneV_isUpperTriangular K F ord)
    (coneV_diag_ne_zero K F ord) hp hi hj hbd
  obtain ⟨_, _, hz_eq⟩ := extended_oo_lazy_V_sup K F ord hp hi hj hbd
  rw [hz_eq] at hz_cc hσ_ne hτ_ne
  rw [← liftCycleEasy_eq_liftCycle]
  have hpz := liftCycleEasy_isRelCycle_CC K F hbd.le hz_cc ht_alive ht_inter
  have hτ_min : K.minTime τ ≤ b := (K.minTime_lt_maxTime τ).le
  have hτ_max : b ≤ K.maxTime τ := le_rfl
  have htτ_mem : min d b ≤ t τ ∧ t τ ≤ max d b := by
    apply ht_inter τ (Finsupp.mem_support_iff.mpr hτ_ne)
    · rw [min_eq_right hbd.le]
    · rw [max_eq_left hbd.le]; exact hτ_min.trans hbd.le
  have htτ_eq : t τ = b := by
    have ha := (K.aliveAt_iff τ (t τ)).mp (ht_alive τ (Finsupp.mem_support_iff.mpr hτ_ne) htτ_mem)
    rw [min_eq_right hbd.le, max_eq_left hbd.le] at htτ_mem
    exact le_antisymm ha.2 htτ_mem.1
  have hτ_pz : liftCycleEasy K F q zLazy d b t 0 (PrismCell.vert τ b hτ_min hτ_max) ≠ 0 := by
    rw [liftCycleEasy_apply_vert_of_eq zLazy d b t 0 τ htτ_eq
      (by rw [min_eq_right hbd.le]) (by rw [max_eq_left hbd.le]; exact hbd.le) hτ_min hτ_max]
    exact hτ_ne
  have hσ_min : K.minTime σ ≤ d := le_rfl
  have hσ_max : d ≤ K.maxTime σ := (K.minTime_lt_maxTime σ).le
  have htσ_mem : min d b ≤ t σ ∧ t σ ≤ max d b := by
    apply ht_inter σ (Finsupp.mem_support_iff.mpr hσ_ne)
    · rw [min_eq_right hbd.le]; exact hbd.le.trans hσ_max
    · rw [max_eq_left hbd.le]
  have htσ_eq : t σ = d := by
    have ha := (K.aliveAt_iff σ (t σ)).mp (ht_alive σ (Finsupp.mem_support_iff.mpr hσ_ne) htσ_mem)
    rw [min_eq_right hbd.le, max_eq_left hbd.le] at htσ_mem
    exact le_antisymm htσ_mem.2 ha.1
  have hσ_pz : liftCycleEasy K F q zLazy d b t 0 (PrismCell.vert σ d hσ_min hσ_max) ≠ 0 := by
    rw [liftCycleEasy_apply_vert_of_eq zLazy d b t 0 σ htσ_eq
      (by rw [min_eq_right hbd.le]; exact hbd.le) (by rw [max_eq_left hbd.le]) hσ_min hσ_max]
    exact hσ_ne
  exact apex_representatives_CC K F hpz rfl hτ_pz rfl hσ_pz

/-- Canonical `chooseTime` instantiation of `extended_oo_correct_succ`
(`clm:extended-oo-correct`). -/
theorem extended_oo_correct_succ_chooseTime (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F]
    {N : ℕ} (ord : ConeFiltrationOrder K N) {i j : Fin N} {q : ℕ}
    {σ : K.Simplex (q + 1)} {τ : K.Simplex (q + 1)}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hi : ord.equiv i = ⟨q + 1, .base σ⟩) (hj : ord.equiv j = ⟨q + 2, .cone τ⟩)
    (hbd : K.maxTime τ < K.minTime σ) :
    let d := K.minTime σ
    let b := K.maxTime τ
    let zLazy := coneBaseOut K F (q + 1) (colToConeChain ord ((coneR K F ord).col j) (q + 1))
    IsApexRepCC K F b d (q + 1) (liftCycle K F q zLazy d b (chooseTime K b d) 0) :=
  extended_oo_correct_succ K F ord hp hi hj hbd (chooseTime K (K.maxTime τ) (K.minTime σ))
    (fun τ' _ h ↦ chooseTime_ht_alive_ge hbd.le τ' h)
    (fun τ' _ h1 h2 ↦ chooseTime_ht_inter_ge hbd.le τ' h1 h2)

/-- Lifting `zLazy = R[τ̂] ∩ K` in degree `0` along `(d, b)` via `liftCycleZero` produces an apex
representative in `H_0(K̄[b, d])` (`clm:extended-oo-correct`). -/
theorem extended_oo_correct_zero (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) {i j : Fin N}
    {σ : K.Simplex 0} {τ : K.Simplex 0}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hi : ord.equiv i = ⟨0, .base σ⟩) (hj : ord.equiv j = ⟨1, .cone τ⟩)
    (hbd : K.maxTime τ < K.minTime σ) (t : K.Simplex 0 → ℤ)
    (ht_alive : let d := K.minTime σ; let b := K.maxTime τ
      let zLazy := coneBaseOut K F 0 (colToConeChain ord ((coneR K F ord).col j) 0)
      ∀ τ' ∈ zLazy.support, min d b ≤ t τ' ∧ t τ' ≤ max d b → K.aliveAt τ' (t τ'))
    (ht_inter : let d := K.minTime σ; let b := K.maxTime τ
      let zLazy := coneBaseOut K F 0 (colToConeChain ord ((coneR K F ord).col j) 0)
      ∀ τ' ∈ zLazy.support, min d b ≤ K.maxTime τ' → K.minTime τ' ≤ max d b →
        min d b ≤ t τ' ∧ t τ' ≤ max d b) :
    let d := K.minTime σ
    let b := K.maxTime τ
    let zLazy := coneBaseOut K F 0 (colToConeChain ord ((coneR K F ord).col j) 0)
    IsApexRepCC K F b d 0 (liftCycleZero K F zLazy d b t) := by
  dsimp only at ht_alive ht_inter ⊢
  set d := K.minTime σ
  set b := K.maxTime τ
  set zLazy := coneBaseOut K F 0 (colToConeChain ord ((coneR K F ord).col j) 0)
  obtain ⟨_, hσ_ne, hτ_ne⟩ := extended_oo_structure K F ord (coneR K F ord) (coneV K F ord)
    (coneBoundaryMatrix_mul_coneV_eq_coneR K F ord) (coneV_isUpperTriangular K F ord)
    (coneV_diag_ne_zero K F ord) hp hi hj hbd
  obtain ⟨_, _, hz_eq⟩ := extended_oo_lazy_V_sup K F ord hp hi hj hbd
  rw [hz_eq] at hσ_ne hτ_ne
  have hpz := liftCycleZero_isRelCycle_CC K F hbd.le zLazy t
  have hτ_min : K.minTime τ ≤ b := (K.minTime_lt_maxTime τ).le
  have hτ_max : b ≤ K.maxTime τ := le_rfl
  have htτ_mem : min d b ≤ t τ ∧ t τ ≤ max d b := by
    apply ht_inter τ (Finsupp.mem_support_iff.mpr hτ_ne)
    · rw [min_eq_right hbd.le]
    · rw [max_eq_left hbd.le]; exact hτ_min.trans hbd.le
  have htτ_eq : t τ = b := by
    have ha := (K.aliveAt_iff τ (t τ)).mp (ht_alive τ (Finsupp.mem_support_iff.mpr hτ_ne) htτ_mem)
    rw [min_eq_right hbd.le, max_eq_left hbd.le] at htτ_mem
    exact le_antisymm ha.2 htτ_mem.1
  have hτ_pz : liftCycleZero K F zLazy d b t (PrismCell.vert τ b hτ_min hτ_max) ≠ 0 := by
    rw [liftCycleZero_apply_vert_of_eq zLazy d b t τ htτ_eq
      (by rw [min_eq_right hbd.le]) (by rw [max_eq_left hbd.le]; exact hbd.le) hτ_min hτ_max]
    exact hτ_ne
  have hσ_min : K.minTime σ ≤ d := le_rfl
  have hσ_max : d ≤ K.maxTime σ := (K.minTime_lt_maxTime σ).le
  have htσ_mem : min d b ≤ t σ ∧ t σ ≤ max d b := by
    apply ht_inter σ (Finsupp.mem_support_iff.mpr hσ_ne)
    · rw [min_eq_right hbd.le]; exact hbd.le.trans hσ_max
    · rw [max_eq_left hbd.le]
  have htσ_eq : t σ = d := by
    have ha := (K.aliveAt_iff σ (t σ)).mp (ht_alive σ (Finsupp.mem_support_iff.mpr hσ_ne) htσ_mem)
    rw [min_eq_right hbd.le, max_eq_left hbd.le] at htσ_mem
    exact le_antisymm htσ_mem.2 ha.1
  have hσ_pz : liftCycleZero K F zLazy d b t (PrismCell.vert σ d hσ_min hσ_max) ≠ 0 := by
    rw [liftCycleZero_apply_vert_of_eq zLazy d b t σ htσ_eq
      (by rw [min_eq_right hbd.le]; exact hbd.le) (by rw [max_eq_left hbd.le]) hσ_min hσ_max]
    exact hσ_ne
  exact apex_representatives_CC K F hpz rfl hτ_pz rfl hσ_pz

/-- Canonical `chooseTime` instantiation of `extended_oo_correct_zero`
(`clm:extended-oo-correct`). -/
theorem extended_oo_correct_zero_chooseTime (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F]
    {N : ℕ} (ord : ConeFiltrationOrder K N) {i j : Fin N}
    {σ : K.Simplex 0} {τ : K.Simplex 0}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hi : ord.equiv i = ⟨0, .base σ⟩) (hj : ord.equiv j = ⟨1, .cone τ⟩)
    (hbd : K.maxTime τ < K.minTime σ) :
    let d := K.minTime σ
    let b := K.maxTime τ
    let zLazy := coneBaseOut K F 0 (colToConeChain ord ((coneR K F ord).col j) 0)
    IsApexRepCC K F b d 0 (liftCycleZero K F zLazy d b (chooseTime K b d)) :=
  extended_oo_correct_zero K F ord hp hi hj hbd (chooseTime K (K.maxTime τ) (K.minTime σ))
    (fun τ' _ h ↦ chooseTime_ht_alive_ge hbd.le τ' h)
    (fun τ' _ h1 h2 ↦ chooseTime_ht_inter_ge hbd.le τ' h1 h2)

/-- In reduced cone persistence `(K̂, {ω})`, no degree-`0` extended `(d, b)` pair `(σ, τ̂)` with
`K.maxTime τ < K.minTime σ` can exist: the `1`-cone `σ̂` precedes `τ̂` and has boundary column
`D.col σ̂ = e_σ`, forcing an earlier column `k ≤ σ̂ < τ̂` to already kill `σ` and contradicting
injectivity of low pivots. Thus `clm:extended-oo-correct` is realized exclusively in degrees
`p = q + 1 ≥ 1`. -/
theorem extended_oo_zero_pair_impossible (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F]
    {N : ℕ} (ord : ConeFiltrationOrder K N) {i j : Fin N}
    {σ : K.Simplex 0} {τ : K.Simplex 0}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hi : ord.equiv i = ⟨0, .base σ⟩) (hj : ord.equiv j = ⟨1, .cone τ⟩)
    (hbd : K.maxTime τ < K.minTime σ) : False := by
  classical
  let j' : Fin N := ord.equiv.symm ⟨1, .cone σ⟩
  have hj' : ord.equiv j' = ⟨1, .cone σ⟩ := ord.equiv.apply_symm_apply _
  have hj'_lt : j' < j := ord.cone_maxTime_lt j' j hj' hj (hbd.trans (K.minTime_lt_maxTime σ))
  have hcol : (coneBoundaryMatrix K F ord).col j' = Pi.single i (1 : F) := by
    ext k
    rw [Matrix.col_apply]
    rcases hk : ord.equiv k with ⟨p, c⟩
    cases p with
    | zero =>
        rw [coneBoundaryMatrix_apply_succ_eq K F ord hk hj', coneBoundary_single_one,
          coneBoundaryCell_cone_zero]
        by_cases hki : k = i
        · subst hki
          have hcb : c = ConeSimplex.base σ := by
            have heq := hk.symm.trans hi
            cases heq
            rfl
          subst hcb
          simp
        · have hcb : c ≠ ConeSimplex.base σ := fun h ↦ hki <| ord.equiv.injective <| by
            rw [hk, hi, h]
          rw [Finsupp.single_eq_of_ne hcb, Pi.single_eq_of_ne hki]
    | succ m =>
        have hki : k ≠ i := fun h ↦ by
          have := (h ▸ hk).symm.trans hi
          cases this
        rw [coneBoundaryMatrix_apply_succ_ne K F ord hk hj' (Nat.succ_ne_zero m),
          Pi.single_eq_of_ne hki]
  have hmem_span : Pi.single i (1 : F) ∈ Submodule.span F
      (Set.range fun k : {k : Fin N // k.1 < j'.1 + 1} ↦ (coneR K F ord).col k.1) := by
    rw [coneR_def, AlgebraicTopology.span_reduceMatrix_prefix_eq]
    exact hcol ▸ Submodule.subset_span ⟨⟨j', Nat.lt_succ_self _⟩, rfl⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span
  obtain ⟨c, hc⟩ := hmem_span
  let α := {k : Fin N // k.1 < j'.1 + 1}
  let s : Finset α := Finset.univ.filter fun k ↦ c k ≠ 0 ∧ (coneR K F ord).col k.1 ≠ 0
  have hs : s.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : (∑ k : α, c k • (coneR K F ord).col k.1) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hknot : k ∉ s := hne ▸ Finset.notMem_empty k
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hknot
      rcases hknot with hc0 | hr0
      · rw [hc0, zero_smul]
      · rw [hr0, smul_zero]
    have hi1 : (Pi.single i (1 : F) : Fin N → F) i = (0 : Fin N → F) i :=
      congrFun (hc.symm.trans hzero) i
    simp at hi1
  let piv : α → Fin N := fun k ↦ if hk : (coneR K F ord).col k.1 ≠ 0 then
    Classical.choose (AlgebraicTopology.exists_lowPivot?_eq_some_of_ne_zero hk) else i
  have hpiv : ∀ k ∈ s, AlgebraicTopology.lowPivot? ((coneR K F ord).col k.1) = some (piv k) := by
    intro k hk
    have hrk : (coneR K F ord).col k.1 ≠ 0 := (Finset.mem_filter.mp hk).2.2
    simp only [piv, dite_eq_left hrk]
    exact Classical.choose_spec (AlgebraicTopology.exists_lowPivot?_eq_some_of_ne_zero hrk)
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image s piv hs
  have hck₀ : c k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2.1
  have hsum_piv : (∑ k : α, c k • (coneR K F ord).col k.1) (piv k₀) =
      c k₀ * (coneR K F ord).col k₀.1 (piv k₀) := by
    rw [Finset.sum_apply, Finset.sum_eq_single k₀]
    · simp [smul_eq_mul]
    · intro k _ hkne
      by_cases hk_mem : k ∈ s
      · have hle : piv k ≤ piv k₀ := hk₀_max k hk_mem
        have hne_p : piv k ≠ piv k₀ := fun heq ↦ hkne <| Subtype.ext <| by
          rw [coneR_def] at hpiv
          exact AlgebraicTopology.reduceMatrix_pivots_injective (coneBoundaryMatrix K F ord)
            (hpiv k hk_mem) (heq ▸ hpiv k₀ hk₀_mem)
        have hzero_entry := AlgebraicTopology.apply_eq_zero_of_lowPivot?_lt
          (hpiv k hk_mem) (lt_of_le_of_ne hle hne_p)
        rw [Matrix.col_apply] at hzero_entry
        simp [smul_eq_mul, hzero_entry]
      · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hk_mem
        rcases hk_mem with hc0 | hr0
        · rw [hc0, zero_smul, Pi.zero_apply]
        · rw [hr0, smul_zero, Pi.zero_apply]
    · intro hnot
      exact absurd (Finset.mem_univ k₀) hnot
  have hne_rhs : (∑ k : α, c k • (coneR K F ord).col k.1) (piv k₀) ≠ 0 := by
    rw [hsum_piv]
    exact mul_ne_zero hck₀ (AlgebraicTopology.apply_of_lowPivot?_eq_some (hpiv k₀ hk₀_mem))
  have hpiv_eq : piv k₀ = i := by
    by_contra hne
    exact hne_rhs (by rw [hc, Pi.single_eq_of_ne hne])
  have hk₀_eq_j : k₀.1 = j := by
    rw [coneR_def] at hpiv hp
    exact AlgebraicTopology.reduceMatrix_pivots_injective (coneBoundaryMatrix K F ord)
      (hpiv k₀ hk₀_mem) (hpiv_eq ▸ hp)
  have hk₀_lt : k₀.1 < j := Nat.lt_of_lt_of_le k₀.2 hj'_lt
  exact absurd hk₀_eq_j (ne_of_lt hk₀_lt)

end ExtendedOO

/-! ### 6. Extended (Closed-Closed) Interval (`sec:extended-cc`) -/

section ExtendedCC

/-- Structural properties of the extended (closed-closed) pair `(z, wInit)` with
`z = V[τ̂] ∩ K_b^{n+1}` and `wInit = -∂(V[τ̂] ∩ (K̂ - K) + z) ∩ K` for any full-rank
upper-triangular decomposition `R = D * V` (`clm:extended-cc-structure`). -/
theorem extended_cc_structure (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) (R V : Matrix (Fin N) (Fin N) F)
    (hDV : coneBoundaryMatrix K F ord * V = R)
    (hV_tri : V.IsUpperTriangular) (hV_diag : ∀ k : Fin N, V k k ≠ 0)
    {i j : Fin N} {q : ℕ} {σ : K.Simplex q} {τ : K.Simplex q}
    (hp : AlgebraicTopology.lowPivot? (R.col j) = some i)
    (hi : ord.equiv i = ⟨q, .base σ⟩) (hj : ord.equiv j = ⟨q + 1, .cone τ⟩)
    (hbd : K.minTime σ < K.maxTime τ) :
    let b := K.minTime σ
    let d := K.maxTime τ
    let vCol := colToConeChain ord (V.col j) (q + 1)
    let γ := coneApexPart K F (q + 1) vCol
    let z := superlevelRestrict K F b (coneBaseOut K F (q + 1) vCol)
    let wInit := - coneBaseOut K F q (coneBoundary K F q (γ + coneBaseIn K F (q + 1) z))
    K.IsBaseRelCycleOO F b d (q + 1) z ∧
      wInit ∈ (K.intervalChains F b b).level q ∧
      ((SemiSimplicialSet.chainComplex K.complex F).d q (q - 1)).hom wInit = 0 ∧
      wInit σ ≠ 0 ∧
      wInit + SemiSimplicialSet.boundary K.complex F q z =
        - coneBaseOut K F q (coneBoundary K F q γ) ∧
      wInit + SemiSimplicialSet.boundary K.complex F q z ∈ (K.superlevelChains F d).level q ∧
      (wInit + SemiSimplicialSet.boundary K.complex F q z) τ ≠ 0 := by
  dsimp only
  set b := K.minTime σ
  set d := K.maxTime τ
  set vCol := colToConeChain ord (V.col j) (q + 1)
  set rCol := colToConeChain ord (R.col j) q
  set γ := coneApexPart K F (q + 1) vCol
  set z := superlevelRestrict K F b (coneBaseOut K F (q + 1) vCol)
  set α₀ := coneBaseOut K F (q + 1) vCol - z
  set wInit := - coneBaseOut K F q (coneBoundary K F q (γ + coneBaseIn K F (q + 1) z))
  have hα₀_sub : α₀ ∈ Finsupp.supported F F ((K.sublevel b).simplices (q + 1)) :=
    sub_superlevelRestrict_mem_sublevel K F b (coneBaseOut K F (q + 1) vCol)
  have hdα₀_sub : SemiSimplicialSet.boundary K.complex F q α₀ ∈
      Finsupp.supported F F ((K.sublevel (b - 1)).simplices q) :=
    K.boundary_mem_sublevel_sub_one F b q hα₀_sub
  have hwInit_eq1 :
      wInit = SemiSimplicialSet.boundary K.complex F q α₀ - coneBaseOut K F q rCol := by
    have hv : vCol = (γ + coneBaseIn K F (q + 1) z) + coneBaseIn K F (q + 1) α₀ := by
      have hsum : z + α₀ = coneBaseOut K F (q + 1) vCol := add_sub_cancel _ _
      calc
        vCol = coneBasePart K F (q + 1) vCol + γ :=
          (coneBasePart_add_coneApexPart K F (q + 1) vCol).symm
        _ = coneBaseIn K F (q + 1) (z + α₀) + γ := by
          rw [coneBasePart_def, LinearMap.comp_apply, hsum]
        _ = (γ + coneBaseIn K F (q + 1) z) + coneBaseIn K F (q + 1) α₀ := by
          rw [map_add]; dsimp only [γ, z]; abel
    have hr_col : rCol = coneBoundary K F q vCol :=
      (coneBoundary_col_eq_of_mul K F ord hDV j q).symm
    have hr : coneBaseOut K F q rCol =
        coneBaseOut K F q (coneBoundary K F q (γ + coneBaseIn K F (q + 1) z)) +
          SemiSimplicialSet.boundary K.complex F q α₀ := by
      rw [hr_col, hv, map_add, map_add, coneBoundary_coneBaseIn, coneBaseOut_coneBaseIn]
    dsimp only [wInit]
    rw [eq_sub_of_add_eq hr.symm, neg_sub]
  have hwInit_add_dz : wInit + SemiSimplicialSet.boundary K.complex F q z =
      - coneBaseOut K F q (coneBoundary K F q γ) := by
    dsimp only [wInit]
    rw [map_add, map_add, coneBoundary_coneBaseIn, coneBaseOut_coneBaseIn, neg_add,
      neg_add_cancel_right]
  have hwInit_add_dz_eq :
      wInit + SemiSimplicialSet.boundary K.complex F q z = - coneApexOut K F q vCol := by
    rw [hwInit_add_dz, coneBaseOut_coneBoundary_coneApexPart]
  have hsum_sup :
      wInit + SemiSimplicialSet.boundary K.complex F q z ∈ (K.superlevelChains F d).level q := by
    rw [hwInit_add_dz_eq]
    refine neg_mem (mem_superlevelChains_of_apply_ne_zero fun τ' hτ' ↦ ?_)
    rw [coneApexOut_apply] at hτ'
    exact maxTime_ge_of_cone_le ord (ord.equiv.apply_symm_apply _) hj
      (le_of_mem_col_of_isUpperTriangular ord hV_tri hτ')
  have hwInit_sub : wInit ∈ (K.sublevelChains F b).level q := by
    rw [hwInit_eq1]
    refine sub_mem ?_ (mem_sublevelChains_of_apply_ne_zero fun σ' hσ' ↦ ?_)
    · rw [ZigzagDeltaComplex.sublevelChains_level]
      exact Finsupp.supported_mono (K.sublevel_mono (by omega : b - 1 ≤ b) q) hdα₀_sub
    · rw [coneBaseOut_apply] at hσ'
      exact minTime_le_of_base_le ord (ord.equiv.apply_symm_apply _) hi
        (le_of_mem_col_of_lowPivot ord hp hσ')
  have hwInit_sup : wInit ∈ (K.superlevelChains F b).level q := by
    have heq : wInit = (wInit + SemiSimplicialSet.boundary K.complex F q z) -
        SemiSimplicialSet.boundary K.complex F q z := (add_sub_cancel_right _ _).symm
    rw [heq]
    refine sub_mem ?_ ?_
    · rw [ZigzagDeltaComplex.superlevelChains_level] at hsum_sup ⊢
      exact Finsupp.supported_mono (K.superlevel_antitone hbd.le q) hsum_sup
    · rw [ZigzagDeltaComplex.superlevelChains_level]
      apply K.boundary_mem_superlevel F b q
      rw [← ZigzagDeltaComplex.superlevelChains_level]
      exact superlevelRestrict_mem_superlevelChains K F b _
  have hwInit_int : wInit ∈ (K.intervalChains F b b).level q :=
    mem_intervalChains_iff.mpr ⟨hwInit_sup, hwInit_sub⟩
  have hrel : K.IsBaseRelCycleOO F b d (q + 1) z := by
    rw [ZigzagDeltaComplex.isBaseRelCycleOO_iff, ChainSubcomplex.isRelCycle_iff_succ,
      ChainSubcomplex.level_top, ChainSubcomplex.level_sup, SemiSimplicialSet.chainComplex_d]
    refine ⟨Submodule.mem_top, ?_⟩
    change SemiSimplicialSet.boundary K.complex F q z ∈
      (K.sublevelChains F b).level q ⊔ (K.superlevelChains F d).level q
    have hsplit : SemiSimplicialSet.boundary K.complex F q z =
        -wInit + (wInit + SemiSimplicialSet.boundary K.complex F q z) :=
      (neg_add_cancel_left _ _).symm
    rw [hsplit]
    exact Submodule.add_mem_sup (neg_mem hwInit_sub) hsum_sup
  have hwInit_cyc : ((SemiSimplicialSet.chainComplex K.complex F).d q (q - 1)).hom wInit = 0 := by
    cases q with
    | zero =>
        rw [(SemiSimplicialSet.chainComplex K.complex F).shape 0 0 (by simp)]
        rfl
    | succ m =>
        rw [Nat.succ_sub_one, SemiSimplicialSet.chainComplex_d]
        change SemiSimplicialSet.boundary K.complex F m wInit = 0
        rw [hwInit_eq1, map_sub, SemiSimplicialSet.boundary_boundary_apply,
          boundary_coneBaseOut_col_eq_zero_of_lowPivot_base K F ord hDV hp hi, sub_zero]
  have hwInit_σ : wInit σ ≠ 0 := by
    rw [hwInit_eq1, Finsupp.sub_apply]
    have hdα₀_σ : SemiSimplicialSet.boundary K.complex F q α₀ σ = 0 := by
      by_contra hne
      have hle : K.minTime σ ≤ b - 1 := by
        simpa [ZigzagDeltaComplex.mem_sublevel_iff] using
          hdα₀_sub (Finsupp.mem_support_iff.mpr hne)
      omega
    rw [hdα₀_σ, zero_sub, neg_ne_zero, coneBaseOut_apply]
    exact coeff_lowPivot_col_ne_zero ord hp hi
  have hsum_τ : (wInit + SemiSimplicialSet.boundary K.complex F q z) τ ≠ 0 := by
    rw [hwInit_add_dz_eq, Finsupp.neg_apply, neg_ne_zero, coneApexOut_apply]
    exact coeff_self_col_ne_zero ord (hV_diag j) hj
  exact ⟨hrel, hwInit_int, hwInit_cyc, hwInit_σ, hwInit_add_dz, hsum_sup, hsum_τ⟩

/-- Under lazy reduction, `V[τ̂] ∩ K ⊆ K_b^{n+1}`, so `zLazy = V[τ̂] ∩ K = z`,
`wLazy = -R[τ̂] ∩ K = wInit`, and `(wLazy + ∂zLazy) τ ≠ 0` (`sec:extended-cc`, Lazy reduction
claim, repaired `+` sign). -/
theorem extended_cc_lazy_structure (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) {i j : Fin N} {q : ℕ}
    {σ : K.Simplex q} {τ : K.Simplex q}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hi : ord.equiv i = ⟨q, .base σ⟩) (hj : ord.equiv j = ⟨q + 1, .cone τ⟩)
    (hbd : K.minTime σ < K.maxTime τ) :
    let b := K.minTime σ
    let d := K.maxTime τ
    let vCol := colToConeChain ord ((coneV K F ord).col j) (q + 1)
    let γ := coneApexPart K F (q + 1) vCol
    let z := superlevelRestrict K F b (coneBaseOut K F (q + 1) vCol)
    let wInit := - coneBaseOut K F q (coneBoundary K F q (γ + coneBaseIn K F (q + 1) z))
    let zLazy := coneBaseOut K F (q + 1) vCol
    let wLazy := - coneBaseOut K F q (colToConeChain ord ((coneR K F ord).col j) q)
    zLazy = z ∧
      wLazy = wInit ∧
      K.IsBaseRelCycleOO F b d (q + 1) zLazy ∧
      wLazy ∈ (K.intervalChains F b b).level q ∧
      wLazy σ ≠ 0 ∧
      (wLazy + SemiSimplicialSet.boundary K.complex F q zLazy) τ ≠ 0 := by
  dsimp only
  have hsup : coneBaseOut K F (q + 1) (colToConeChain ord ((coneV K F ord).col j) (q + 1)) ∈
      (K.superlevelChains F (K.minTime σ)).level (q + 1) := by
    refine mem_superlevelChains_of_apply_ne_zero fun τ' hτ' ↦ ?_
    have hmin := coneBaseOut_V_col_lazy_subset K F ord hp hi hj hτ'
    have hlt := K.minTime_lt_maxTime τ'
    omega
  have hz_eq :
      coneBaseOut K F (q + 1) (colToConeChain ord ((coneV K F ord).col j) (q + 1)) =
        superlevelRestrict K F (K.minTime σ)
          (coneBaseOut K F (q + 1) (colToConeChain ord ((coneV K F ord).col j) (q + 1))) :=
    (superlevelRestrict_eq_self K F (K.minTime σ) hsup).symm
  have hw_eq :
      - coneBaseOut K F q (colToConeChain ord ((coneR K F ord).col j) q) =
        - coneBaseOut K F q (coneBoundary K F q
          (coneApexPart K F (q + 1) (colToConeChain ord ((coneV K F ord).col j) (q + 1)) +
            coneBaseIn K F (q + 1) (superlevelRestrict K F (K.minTime σ)
              (coneBaseOut K F (q + 1)
                (colToConeChain ord ((coneV K F ord).col j) (q + 1)))))) := by
    have hcb : coneBaseIn K F (q + 1)
        (coneBaseOut K F (q + 1) (colToConeChain ord ((coneV K F ord).col j) (q + 1))) =
        coneBasePart K F (q + 1) (colToConeChain ord ((coneV K F ord).col j) (q + 1)) := by
      rw [coneBasePart_def]; rfl
    rw [← hz_eq, hcb, add_comm (coneApexPart K F (q + 1) _), coneBasePart_add_coneApexPart,
      coneBoundary_V_col_eq_R_col K F ord j q]
  obtain ⟨hrel, hw_int, _, hw_σ, _, _, hsum_τ⟩ :=
    extended_cc_structure K F ord (coneR K F ord) (coneV K F ord)
      (coneBoundaryMatrix_mul_coneV_eq_coneR K F ord) (coneV_isUpperTriangular K F ord)
      (coneV_diag_ne_zero K F ord) hp hi hj hbd
  dsimp only at hrel hw_int hw_σ hsum_τ
  rw [← hw_eq] at hw_int hw_σ hsum_τ
  rw [← hz_eq] at hrel hsum_τ
  exact ⟨hz_eq, hw_eq, hrel, hw_int, hw_σ, hsum_τ⟩

/-- Lifting `zLazy = V[τ̂] ∩ K` along `(b, d)` with `wLazy = -R[τ̂] ∩ K` produces an apex
representative in `H_{q+1}(K̄(b, d))` (`clm:extended-cc-correct`). -/
theorem extended_cc_correct (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) {i j : Fin N} {q : ℕ}
    {σ : K.Simplex q} {τ : K.Simplex q}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hi : ord.equiv i = ⟨q, .base σ⟩) (hj : ord.equiv j = ⟨q + 1, .cone τ⟩)
    (hbd : K.minTime σ < K.maxTime τ) (t : K.Simplex (q + 1) → ℤ)
    (ht_alive : let b := K.minTime σ; let d := K.maxTime τ
      let zLazy := coneBaseOut K F (q + 1) (colToConeChain ord ((coneV K F ord).col j) (q + 1))
      ∀ τ' ∈ zLazy.support, min b d ≤ t τ' ∧ t τ' ≤ max b d → K.aliveAt τ' (t τ'))
    (ht_inter : let b := K.minTime σ; let d := K.maxTime τ
      let zLazy := coneBaseOut K F (q + 1) (colToConeChain ord ((coneV K F ord).col j) (q + 1))
      ∀ τ' ∈ zLazy.support, min b d ≤ K.maxTime τ' → K.minTime τ' ≤ max b d →
        min b d ≤ t τ' ∧ t τ' ≤ max b d) :
    let b := K.minTime σ
    let d := K.maxTime τ
    let zLazy := coneBaseOut K F (q + 1) (colToConeChain ord ((coneV K F ord).col j) (q + 1))
    let wLazy := - coneBaseOut K F q (colToConeChain ord ((coneR K F ord).col j) q)
    IsApexRepOO K F b d (q + 1) (liftCycle K F q zLazy b d t wLazy) := by
  dsimp only at ht_alive ht_inter ⊢
  set b := K.minTime σ
  set d := K.maxTime τ
  set zLazy := coneBaseOut K F (q + 1) (colToConeChain ord ((coneV K F ord).col j) (q + 1))
  set wLazy := - coneBaseOut K F q (colToConeChain ord ((coneR K F ord).col j) q)
  obtain ⟨_, _, hw_cyc, _, _, hsum_sup, _⟩ :=
    extended_cc_structure K F ord (coneR K F ord) (coneV K F ord)
      (coneBoundaryMatrix_mul_coneV_eq_coneR K F ord) (coneV_isUpperTriangular K F ord)
      (coneV_diag_ne_zero K F ord) hp hi hj hbd
  obtain ⟨hz_eq, hw_eq, _, hw_int, hw_σ, hsum_τ⟩ :=
    extended_cc_lazy_structure K F ord hp hi hj hbd
  dsimp only at hw_cyc hsum_sup hw_int hw_σ hsum_τ
  rw [← hw_eq] at hw_cyc hsum_sup
  rw [← hz_eq] at hsum_sup
  have hz_sup : zLazy ∈ (K.superlevelChains F b).level (q + 1) := by
    dsimp only [zLazy]
    rw [hz_eq]
    exact superlevelRestrict_mem_superlevelChains K F b _
  rw [← liftCycleEasy_eq_liftCycle]
  have hpz := liftCycleEasy_isRelCycle_OO K F hbd.le hw_cyc hw_int hz_sup hsum_sup
    ht_alive ht_inter
  have hbd_pz := prismBoundary_liftCycleEasy_OO K F hbd.le hw_cyc hw_int hz_sup hsum_sup
    ht_alive ht_inter
  have hσ_min : K.minTime σ ≤ b := le_rfl
  have hσ_max : b ≤ K.maxTime σ := (K.minTime_lt_maxTime σ).le
  have hσ_pz : (prismBoundary K F q (liftCycleEasy K F q zLazy b d t wLazy))
      (PrismCell.vert σ b hσ_min hσ_max) ≠ 0 := by
    rw [prismBoundary_liftCycleEasy_apply_vert_start K F hbd.ne hbd_pz σ hσ_min hσ_max]
    exact neg_ne_zero.mpr hw_σ
  have hτ_min : K.minTime τ ≤ d := (K.minTime_lt_maxTime τ).le
  have hτ_max : d ≤ K.maxTime τ := le_rfl
  have hτ_pz : (prismBoundary K F q (liftCycleEasy K F q zLazy b d t wLazy))
      (PrismCell.vert τ d hτ_min hτ_max) ≠ 0 := by
    rw [prismBoundary_liftCycleEasy_apply_vert_finish K F hbd.ne hbd_pz τ hτ_min hτ_max,
      liftCycleEasyFinalW_eq]
    have hres := boundary_zRestrict_apply_eq_of_maxTime_le K F (x := b) (y := d)
      (by rw [max_eq_right hbd.le]) (by rw [min_eq_left hbd.le]; exact hz_sup) ht_inter
    rw [Finsupp.add_apply, hres, ← Finsupp.add_apply]
    exact hsum_τ
  exact apex_representatives_OO K F hbd hpz rfl hσ_pz rfl hτ_pz

/-- Canonical `chooseTime` instantiation of `extended_cc_correct`
(`clm:extended-cc-correct`). -/
theorem extended_cc_correct_chooseTime (K : ZigzagDeltaComplex.{u}) (F : Type v) [Field F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) {i j : Fin N} {q : ℕ}
    {σ : K.Simplex q} {τ : K.Simplex q}
    (hp : AlgebraicTopology.lowPivot? ((coneR K F ord).col j) = some i)
    (hi : ord.equiv i = ⟨q, .base σ⟩) (hj : ord.equiv j = ⟨q + 1, .cone τ⟩)
    (hbd : K.minTime σ < K.maxTime τ) :
    let b := K.minTime σ
    let d := K.maxTime τ
    let zLazy := coneBaseOut K F (q + 1) (colToConeChain ord ((coneV K F ord).col j) (q + 1))
    let wLazy := - coneBaseOut K F q (colToConeChain ord ((coneR K F ord).col j) q)
    IsApexRepOO K F b d (q + 1) (liftCycle K F q zLazy b d (chooseTime K b d) wLazy) :=
  extended_cc_correct K F ord hp hi hj hbd (chooseTime K (K.minTime σ) (K.maxTime τ))
    (fun τ' _ h ↦ chooseTime_ht_alive_le hbd.le τ' h)
    (fun τ' _ h1 h2 ↦ chooseTime_ht_inter_le hbd.le τ' h1 h2)

end ExtendedCC

end Papers.arxiv_2502_17704
end

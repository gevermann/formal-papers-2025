module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Tolsa, "Riesz transforms and the
   BAUPP and BWGL criteria for uniform rectifiability", arXiv:2509.26547v1,
   https://arxiv.org/abs/2509.26547v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuantitativeRectifiability.ParallelPlanes
public import PaperLib.Analysis.QuantitativeRectifiability.DyadicWavelets

/-!
# Definitions and Basic Infrastructure for arXiv:2509.26547

Foundational bridges, normalized set means, dyadic Carleson families, and horizontal slab /
closed cylinder geometry for the formalization of Xavier Tolsa's paper *Riesz transforms and the
BAUPP and BWGL criteria for uniform rectifiability* (`arXiv:2509.26547`).

## Main declarations

* `Papers.«arxiv-2509.26547».isADRegularMeasureOn_support`: bridges
  `MeasureTheory.IsADRegularMeasureWith` to `MeasureTheory.IsADRegularMeasureOn` on `μ.support`.
* `Papers.«arxiv-2509.26547».setMean`: normalized $\mu$-mean $m_S(f) = \mu(S)^{-1} \int_S f\,d\mu$.
* `Papers.«arxiv-2509.26547».isDyadicBAUPP`, `Papers.«arxiv-2509.26547».isDyadicBWGL`,
  `Papers.«arxiv-2509.26547».dyadicBadBWGL`, `Papers.«arxiv-2509.26547».dyadicAncestorBadBAUPP`,
  `Papers.«arxiv-2509.26547».dyadicFilteredBad`: dyadic multi-scale cube classes.
* `Papers.«arxiv-2509.26547».IsCarlesonFamilyOn`: scale-bounded dyadic Carleson families.
* `Papers.«arxiv-2509.26547».ClosedCylinder`, `Papers.«arxiv-2509.26547».horizontalSlab`,
  `Papers.«arxiv-2509.26547».openHorizontalSlab`: axis-vertical cylinders and horizontal slabs in
  $\mathbb{R}^{n+1}$.
* `Papers.«arxiv-2509.26547».bwgl_implies_baupp`, `Papers.«arxiv-2509.26547».baupp_implies_baup`:
  Section 1 hierarchy.

## Source correspondence

* `BAUP-BWGL.tex` (`arXiv:2509.26547`, Section 1 lines 267–348 and
  Section 2 setup lines 356–446).

## Formalization notes

See `README.md#formalization-notes` (Items 1–3): `isDyadicBWGL` uses single $n$-planes
(`IsBWGLAt`, matching `BAUP-BWGL.tex:315, 377, 404`), and `dyadicFilteredBad` quantifies over
`0 ≤ j ≤ m` (reconciling line 382 with lines 380 and 394).
-/

public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_26547

/-! ### 1. Ahlfors–David Measure Bridges and Section 1 Hierarchy -/

section MeasureBridges

/-- Bridge from `MeasureTheory.IsADRegularMeasureWith` to `MeasureTheory.IsADRegularMeasureOn`
on `μ.support`. -/
theorem isADRegularMeasureOn_support {m d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureWith d C μ) :
    IsADRegularMeasureOn d C μ μ.support :=
  ⟨hμ.pos_constant, hμ.measure_compl_support, fun _ hx _ hr hd ↦
    ⟨hμ.lower_bound hx hr hd, hμ.upper_bound hx hr hd⟩⟩

/-- Every Ahlfors–David regular measure is locally finite (`IsLocallyFiniteMeasure`). -/
theorem isLocallyFiniteMeasure_of_adr {m d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureWith d C μ) :
    IsLocallyFiniteMeasure μ := by
  have := hμ.isFiniteMeasureOnCompacts
  infer_instance

/-- Every cube in a David–Semmes lattice on `μ.support` has finite, positive measure and
satisfies two-sided $(d, C)$-ADR real measure bounds whenever
$2\ell(Q) \le \mathrm{diam}(\mathrm{supp}\,\mu)$. -/
theorem cube_measure_real_bounds {m d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureWith d C μ)
    {D : DavidSemmesLattice m μ.support} (Q : D.Cube)
    (hscale : ENNReal.ofReal (2 * Q.sideLength) ≤ Metric.ediam μ.support) :
    C⁻¹ * (1 / 1024 : ℝ) ^ d * Q.sideLength ^ d ≤ μ.real Q.carrier ∧
      μ.real Q.carrier ≤ C * (2 : ℝ) ^ d * Q.sideLength ^ d ∧
      0 < μ.real Q.carrier ∧ μ Q.carrier ≠ ⊤ := by
  have hC := hμ.pos_constant
  have hQ := Q.sideLength_pos
  obtain ⟨hlo, hhi⟩ := D.measure_cube_bounds (isADRegularMeasureOn_support hμ) Q hscale
  have hfin : μ Q.carrier ≠ ⊤ := (hhi.trans_lt ENNReal.ofReal_lt_top).ne
  have hlo_nonneg : 0 ≤ C⁻¹ * (1 / 1024 : ℝ) ^ d * Q.sideLength ^ d := by positivity
  have hhi_nonneg : 0 ≤ C * (2 : ℝ) ^ d * Q.sideLength ^ d := by positivity
  have hlo_real : C⁻¹ * (1 / 1024 : ℝ) ^ d * Q.sideLength ^ d ≤ μ.real Q.carrier := by
    rw [Measure.real, ← ENNReal.toReal_ofReal hlo_nonneg]
    exact ENNReal.toReal_mono hfin hlo
  have hhi_real : μ.real Q.carrier ≤ C * (2 : ℝ) ^ d * Q.sideLength ^ d := by
    rw [Measure.real, ← ENNReal.toReal_ofReal hhi_nonneg]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
  have hpos : 0 < μ.real Q.carrier := lt_of_lt_of_le (by positivity) hlo_real
  exact ⟨hlo_real, hhi_real, hpos, hfin⟩

/-- Section 1 implication `BWGL ⇒ BAUPP`. -/
theorem bwgl_implies_baupp {m n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    (h : HasBWGL n μ) : HasBAUPP n μ := h.hasBAUPP

/-- Section 1 implication `BAUPP ⇒ BAUP`. -/
theorem baupp_implies_baup {m n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    (h : HasBAUPP n μ) : HasBAUP n μ := h.hasBAUP

end MeasureBridges

/-! ### 2. Normalized Set Means -/

section SetMean

/-- Normalized $\mu$-mean $m_S(f) = \mu(S)^{-1} \int_S f\,d\mu$ of a vector-valued function
on a set $S$. -/
noncomputable def setMean {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure (EuclideanSpace ℝ (Fin m))) (S : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) : F :=
  (μ.real S)⁻¹ • ∫ y in S, f y ∂μ

/-- Definitional expansion of `Papers.«arxiv-2509.26547».setMean`. -/
theorem setMean_def {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure (EuclideanSpace ℝ (Fin m))) (S : Set (EuclideanSpace ℝ (Fin m))) :
    setMean (F := F) μ S = fun f ↦ (μ.real S)⁻¹ • ∫ y in S, f y ∂μ := by rfl

/-- Evaluation formula for `Papers.«arxiv-2509.26547».setMean` via `μ.real S`. -/
@[simp, grind =]
theorem setMean_apply {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure (EuclideanSpace ℝ (Fin m))) (S : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → F) :
    setMean μ S f = (μ.real S)⁻¹ • ∫ y in S, f y ∂μ := by rfl

/-- Additivity of `setMean` under set integrability. -/
theorem setMean_add {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin m))}
    {f g : EuclideanSpace ℝ (Fin m) → F}
    (hf : IntegrableOn f S μ) (hg : IntegrableOn g S μ) :
    setMean μ S (f + g) = setMean μ S f + setMean μ S g := by
  simp only [setMean_apply, Pi.add_apply, integral_add hf hg, smul_add]

/-- Subtractivity of `setMean` under set integrability. -/
theorem setMean_sub {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin m))}
    {f g : EuclideanSpace ℝ (Fin m) → F}
    (hf : IntegrableOn f S μ) (hg : IntegrableOn g S μ) :
    setMean μ S (f - g) = setMean μ S f - setMean μ S g := by
  simp only [setMean_apply, Pi.sub_apply, integral_sub hf hg, smul_sub]

/-- Commutation of a continuous linear map with `setMean`. -/
theorem continuousLinearMap_setMean {m : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {μ : Measure (EuclideanSpace ℝ (Fin m))}
    {S : Set (EuclideanSpace ℝ (Fin m))} {f : EuclideanSpace ℝ (Fin m) → E}
    (hf : IntegrableOn f S μ) :
    L (setMean μ S f) = setMean μ S (fun y ↦ L (f y)) := by
  simp only [setMean_apply, map_smul, L.integral_comp_comm hf]

/-- Pointwise norm bound implies bound on the norm of `setMean`. -/
theorem norm_setMean_le {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (EuclideanSpace ℝ (Fin m))} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hSm : MeasurableSet S) {f : EuclideanSpace ℝ (Fin m) → F} {M : ℝ} (hM : 0 ≤ M)
    (hf : IntegrableOn f S μ) (hpt : ∀ y ∈ S, ‖f y‖ ≤ M) :
    ‖setMean μ S f‖ ≤ M := by
  by_cases hS : μ.real S = 0
  · simp [setMean_apply, hS, hM]
  · have hpos : 0 < μ.real S :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hS)
    have hS_top : μ S ≠ ⊤ := fun htop ↦ hS (by simp [Measure.real, htop])
    rw [setMean_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_le_iff₀ hpos]
    calc ‖∫ y in S, f y ∂μ‖
        ≤ ∫ y in S, ‖f y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in S, M ∂μ :=
          setIntegral_mono_on hf.norm (integrableOn_const hS_top) hSm hpt
      _ = μ.real S * M := by rw [setIntegral_const, smul_eq_mul]

end SetMean

/-! ### 3. Dyadic Plane Conditions and Carleson Families -/

section DyadicPlaneFamilies

/-- Dyadic $\mathrm{BAUPP}(\varepsilon)$ condition on a cube $Q$
(using $B_Q = B(x_Q, 2\ell(Q))$). -/
def isDyadicBAUPP (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    {D : DavidSemmesLattice (n + 1) μ.support} (Q : D.Cube) (ε : ℝ) : Prop :=
  IsBAUPPAt n μ.support Q.center (2 * Q.sideLength) ε

/-- Definitional expansion of `Papers.«arxiv-2509.26547».isDyadicBAUPP`. -/
theorem isDyadicBAUPP_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    {D : DavidSemmesLattice (n + 1) μ.support} (Q : D.Cube) (ε : ℝ) :
    isDyadicBAUPP n μ Q ε = IsBAUPPAt n μ.support Q.center (2 * Q.sideLength) ε := by rfl

/-- Logical characterization of `Papers.«arxiv-2509.26547».isDyadicBAUPP`. -/
@[simp, grind =]
theorem isDyadicBAUPP_iff {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {D : DavidSemmesLattice (n + 1) μ.support} {Q : D.Cube} {ε : ℝ} :
    isDyadicBAUPP n μ Q ε ↔ IsBAUPPAt n μ.support Q.center (2 * Q.sideLength) ε := Iff.rfl

/-- Dyadic $\mathrm{BWGL}(\delta)$ condition on a cube $Q$ (using $B_Q = B(x_Q, 2\ell(Q))$). -/
def isDyadicBWGL (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    {D : DavidSemmesLattice (n + 1) μ.support} (Q : D.Cube) (δ : ℝ) : Prop :=
  IsBWGLAt n μ.support Q.center (2 * Q.sideLength) δ

/-- Definitional expansion of `Papers.«arxiv-2509.26547».isDyadicBWGL`. -/
theorem isDyadicBWGL_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    {D : DavidSemmesLattice (n + 1) μ.support} (Q : D.Cube) (δ : ℝ) :
    isDyadicBWGL n μ Q δ = IsBWGLAt n μ.support Q.center (2 * Q.sideLength) δ := by rfl

/-- Logical characterization of `Papers.«arxiv-2509.26547».isDyadicBWGL`. -/
@[simp, grind =]
theorem isDyadicBWGL_iff {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {D : DavidSemmesLattice (n + 1) μ.support} {Q : D.Cube} {δ : ℝ} :
    isDyadicBWGL n μ Q δ ↔ IsBWGLAt n μ.support Q.center (2 * Q.sideLength) δ := Iff.rfl

/-- Bad $\mathrm{BWGL}$ dyadic cube family $\mathcal{B}(\delta)$. -/
def dyadicBadBWGL (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (D : DavidSemmesLattice (n + 1) μ.support) (δ : ℝ) : Set D.Cube :=
  {Q | ¬ isDyadicBWGL n μ Q δ}

/-- Definitional expansion of `Papers.«arxiv-2509.26547».dyadicBadBWGL`. -/
theorem dyadicBadBWGL_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (D : DavidSemmesLattice (n + 1) μ.support) (δ : ℝ) :
    dyadicBadBWGL n μ D δ = {Q | ¬ isDyadicBWGL n μ Q δ} := by rfl

/-- Membership characterization for `dyadicBadBWGL`. -/
@[simp, grind =]
theorem mem_dyadicBadBWGL_iff {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {D : DavidSemmesLattice (n + 1) μ.support} {δ : ℝ} {Q : D.Cube} :
    Q ∈ dyadicBadBWGL n μ D δ ↔ ¬ isDyadicBWGL n μ Q δ := Iff.rfl

/-- Ancestor-bad $\mathrm{BAUPP}$ family $\mathcal{A}^m(\varepsilon) =
\{Q \in \mathcal{D} : \exists 0 \le j \le m,\; Q^{(j)} \notin \mathrm{BAUPP}(\varepsilon)\}$. -/
def dyadicAncestorBadBAUPP (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (D : DavidSemmesLattice (n + 1) μ.support) (m : ℕ) (ε : ℝ) : Set D.Cube :=
  {Q | ∃ j ≤ m, ¬ isDyadicBAUPP n μ (Q.ancestor j) ε}

/-- Definitional expansion of `Papers.«arxiv-2509.26547».dyadicAncestorBadBAUPP`. -/
theorem dyadicAncestorBadBAUPP_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (D : DavidSemmesLattice (n + 1) μ.support) (m : ℕ) (ε : ℝ) :
    dyadicAncestorBadBAUPP n μ D m ε =
      {Q | ∃ j ≤ m, ¬ isDyadicBAUPP n μ (Q.ancestor j) ε} := by rfl

/-- Membership characterization for `dyadicAncestorBadBAUPP`. -/
@[simp, grind =]
theorem mem_dyadicAncestorBadBAUPP_iff {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {D : DavidSemmesLattice (n + 1) μ.support} {m : ℕ} {ε : ℝ} {Q : D.Cube} :
    Q ∈ dyadicAncestorBadBAUPP n μ D m ε ↔ ∃ j ≤ m, ¬ isDyadicBAUPP n μ (Q.ancestor j) ε :=
  Iff.rfl

/-- Filtered bad cube family $\mathcal{B}_m^*(\delta) =
\mathcal{B}(\delta) \cap \{Q \in \mathcal{D} : \forall 0 \le j \le m,\;
Q^{(j)} \in \mathrm{BAUPP}(\varepsilon)\}$. -/
def dyadicFilteredBad (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (D : DavidSemmesLattice (n + 1) μ.support) (m : ℕ) (δ ε : ℝ) : Set D.Cube :=
  {Q | ¬ isDyadicBWGL n μ Q δ ∧ ∀ j ≤ m, isDyadicBAUPP n μ (Q.ancestor j) ε}

/-- Definitional expansion of `Papers.«arxiv-2509.26547».dyadicFilteredBad`. -/
theorem dyadicFilteredBad_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (D : DavidSemmesLattice (n + 1) μ.support) (m : ℕ) (δ ε : ℝ) :
    dyadicFilteredBad n μ D m δ ε =
      {Q | ¬ isDyadicBWGL n μ Q δ ∧ ∀ j ≤ m, isDyadicBAUPP n μ (Q.ancestor j) ε} := by rfl

/-- Membership characterization for `dyadicFilteredBad`. -/
@[simp, grind =]
theorem mem_dyadicFilteredBad_iff {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {D : DavidSemmesLattice (n + 1) μ.support} {m : ℕ} {δ ε : ℝ} {Q : D.Cube} :
    Q ∈ dyadicFilteredBad n μ D m δ ε ↔
      ¬ isDyadicBWGL n μ Q δ ∧ ∀ j ≤ m, isDyadicBAUPP n μ (Q.ancestor j) ε := Iff.rfl

/-- Partition of $\mathcal{B}(\delta)$ into $\mathcal{A}^m(\varepsilon) \cup
\mathcal{B}_m^*(\delta)$. -/
theorem dyadicBadBWGL_subset_ancestorBad_union_filteredBad (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (D : DavidSemmesLattice (n + 1) μ.support)
    (m : ℕ) (δ ε : ℝ) :
    dyadicBadBWGL n μ D δ ⊆
      dyadicAncestorBadBAUPP n μ D m ε ∪ dyadicFilteredBad n μ D m δ ε := by
  intro Q hQ
  by_cases hanc : ∀ j ≤ m, isDyadicBAUPP n μ (Q.ancestor j) ε
  · exact Or.inr ⟨hQ, hanc⟩
  · push Not at hanc
    exact Or.inl hanc

/-- A cube family $S \subseteq \mathcal{D}$ is a Carleson family up to scale ratio
$K_{\mathrm{scale}}$ with constant $C_{\mathrm{car}} \ge 0$ if
$\sum_{Q \in \mathcal{D}(R) \cap S} \mu(Q) \le C_{\mathrm{car}} \mu(R)$ for every top cube
$R$ with $K_{\mathrm{scale}} \ell(R) \le \mathrm{diam}(\mathrm{supp}\,\mu)$. -/
def IsCarlesonFamilyOn {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (D : DavidSemmesLattice m E) (μ : Measure (EuclideanSpace ℝ (Fin m)))
    (S : Set D.Cube) (C_car K_scale : ℝ) : Prop :=
  0 ≤ C_car ∧ ∀ R : D.Cube, ENNReal.ofReal (K_scale * R.sideLength) ≤ Metric.ediam E →
    (∑' Q : {Q : D.Cube // Q.IsDescendantOf R ∧ Q ∈ S}, μ Q.1.carrier) ≤
      ENNReal.ofReal C_car * μ R.carrier

/-- Definitional expansion of `Papers.«arxiv-2509.26547».IsCarlesonFamilyOn`. -/
theorem isCarlesonFamilyOn_def {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (D : DavidSemmesLattice m E) (μ : Measure (EuclideanSpace ℝ (Fin m)))
    (S : Set D.Cube) (C_car K_scale : ℝ) :
    IsCarlesonFamilyOn D μ S C_car K_scale = (0 ≤ C_car ∧
      ∀ R : D.Cube, ENNReal.ofReal (K_scale * R.sideLength) ≤ Metric.ediam E →
        (∑' Q : {Q : D.Cube // Q.IsDescendantOf R ∧ Q ∈ S}, μ Q.1.carrier) ≤
          ENNReal.ofReal C_car * μ R.carrier) := by rfl

/-- Logical characterization of `IsCarlesonFamilyOn`. -/
@[simp, grind =]
theorem isCarlesonFamilyOn_iff {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    {S : Set D.Cube} {C_car K_scale : ℝ} :
    IsCarlesonFamilyOn D μ S C_car K_scale ↔ 0 ≤ C_car ∧
      ∀ R : D.Cube, ENNReal.ofReal (K_scale * R.sideLength) ≤ Metric.ediam E →
        (∑' Q : {Q : D.Cube // Q.IsDescendantOf R ∧ Q ∈ S}, μ Q.1.carrier) ≤
          ENNReal.ofReal C_car * μ R.carrier := Iff.rfl

/-- Subset and parameter monotonicity for `IsCarlesonFamilyOn`. -/
theorem IsCarlesonFamilyOn.mono {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    {S₁ S₂ : Set D.Cube} {C₁ C₂ K₁ K₂ : ℝ}
    (h : IsCarlesonFamilyOn D μ S₂ C₁ K₁) (hS : S₁ ⊆ S₂) (hC : C₁ ≤ C₂) (hK : K₁ ≤ K₂) :
    IsCarlesonFamilyOn D μ S₁ C₂ K₂ := by
  refine ⟨h.1.trans hC, fun R hR ↦ ?_⟩
  have hR₁ : ENNReal.ofReal (K₁ * R.sideLength) ≤ Metric.ediam E :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK R.sideLength_nonneg)).trans hR
  let ι : {Q : D.Cube // Q.IsDescendantOf R ∧ Q ∈ S₁} →
      {Q : D.Cube // Q.IsDescendantOf R ∧ Q ∈ S₂} :=
    fun Q ↦ ⟨Q.1, Q.2.1, hS Q.2.2⟩
  have hι_inj : Function.Injective ι := fun ⟨_, _⟩ ⟨_, _⟩ hq ↦ by cases hq; rfl
  calc (∑' Q : {Q : D.Cube // Q.IsDescendantOf R ∧ Q ∈ S₁}, μ Q.1.carrier)
      ≤ (∑' Q : {Q : D.Cube // Q.IsDescendantOf R ∧ Q ∈ S₂}, μ Q.1.carrier) :=
        tsum_comp_le_tsum_of_injective hι_inj (fun Q ↦ μ Q.1.carrier)
    _ ≤ ENNReal.ofReal C₁ * μ R.carrier := h.2 R hR₁
    _ ≤ ENNReal.ofReal C₂ * μ R.carrier := by gcongr

private lemma finset_sum_subtype_le_tsum {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    {R : D.Cube} {S T : Set D.Cube}
    (F : Finset {Q : D.Cube // Q.IsDescendantOf R ∧ Q ∈ T})
    (P_sub : {Q : D.Cube // Q.IsDescendantOf R ∧ Q ∈ T} → Prop) [DecidablePred P_sub]
    (hP : ∀ Q : {Q : D.Cube // Q.IsDescendantOf R ∧ Q ∈ T}, P_sub Q → Q.1 ∈ S) :
    ∑ Q ∈ F.filter P_sub, μ Q.1.carrier ≤
      ∑' Q : {Q : D.Cube // Q.IsDescendantOf R ∧ Q ∈ S}, μ Q.1.carrier := by
  classical
  let f : {Q : {Q : D.Cube // Q.IsDescendantOf R ∧ Q ∈ T} // Q ∈ F.filter P_sub} →
      {Q : D.Cube // Q.IsDescendantOf R ∧ Q ∈ S} :=
    fun Q ↦ ⟨Q.1.1, Q.1.2.1, hP Q.1 (Finset.mem_filter.mp Q.2).2⟩
  have hf_inj : Function.Injective f := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
    cases h; rfl
  calc ∑ Q ∈ F.filter P_sub, μ Q.1.carrier
      = ∑ Q ∈ (F.filter P_sub).attach, μ (f Q).1.carrier := by
          rw [← Finset.sum_attach (F.filter P_sub) (fun Q ↦ μ Q.1.carrier)]
    _ = ∑ Q ∈ ((F.filter P_sub).attach).image f, μ Q.1.carrier :=
          (Finset.sum_image (f := fun Q : {Q : D.Cube // Q.IsDescendantOf R ∧ Q ∈ S} ↦
            μ Q.1.carrier) (fun _ _ _ _ h ↦ hf_inj h)).symm
    _ ≤ ∑' Q : {Q : D.Cube // Q.IsDescendantOf R ∧ Q ∈ S}, μ Q.1.carrier :=
          sum_le_tsum (((F.filter P_sub).attach).image f)

/-- Union stability for `IsCarlesonFamilyOn`. -/
theorem IsCarlesonFamilyOn.union {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    {S₁ S₂ : Set D.Cube} {C₁ C₂ K : ℝ}
    (h₁ : IsCarlesonFamilyOn D μ S₁ C₁ K) (h₂ : IsCarlesonFamilyOn D μ S₂ C₂ K) :
    IsCarlesonFamilyOn D μ (S₁ ∪ S₂) (C₁ + C₂) K := by
  classical
  refine ⟨add_nonneg h₁.1 h₂.1, fun R hR ↦ ?_⟩
  refine ((CompleteLattice.summable (α := ℝ≥0∞)).tsum_le_of_sum_le fun F ↦ ?_).trans
    (by rw [ENNReal.ofReal_add h₁.1 h₂.1, add_mul])
  have hsplit : ∑ Q ∈ F, μ Q.1.carrier ≤
      ∑ Q ∈ F.filter (fun Q ↦ Q.1 ∈ S₁), μ Q.1.carrier +
      ∑ Q ∈ F.filter (fun Q ↦ Q.1 ∈ S₂), μ Q.1.carrier := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun Q ↦ Q.1 ∈ S₁)]
    refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ zero_le))
    intro Q hQ
    rw [Finset.mem_filter] at hQ ⊢
    exact ⟨hQ.1, Or.resolve_left Q.2.2 hQ.2⟩
  refine hsplit.trans (add_le_add ?_ ?_)
  · exact (finset_sum_subtype_le_tsum F (fun Q ↦ Q.1 ∈ S₁) (fun _ h ↦ h)).trans (h₁.2 R hR)
  · exact (finset_sum_subtype_le_tsum F (fun Q ↦ Q.1 ∈ S₂) (fun _ h ↦ h)).trans (h₂.2 R hR)

end DyadicPlaneFamilies

/-! ### 4. Closed Vertical Cylinders and Horizontal Slabs -/

section CylindersAndSlabs

/-- Closed horizontal slab $\{y \in \mathbb{R}^{n+1} : z_{\min} \le y_n \le z_{\max}\}$. -/
def horizontalSlab (n : ℕ) (zMin zMax : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {y | zMin ≤ y (Fin.last n) ∧ y (Fin.last n) ≤ zMax}

/-- Definitional expansion of `horizontalSlab`. -/
theorem horizontalSlab_def (n : ℕ) (zMin zMax : ℝ) :
    horizontalSlab n zMin zMax =
      {y | zMin ≤ y (Fin.last n) ∧ y (Fin.last n) ≤ zMax} := by rfl

/-- Membership characterization for `horizontalSlab`. -/
@[simp, grind =]
theorem mem_horizontalSlab_iff {n : ℕ} {zMin zMax : ℝ} {y : EuclideanSpace ℝ (Fin (n + 1))} :
    y ∈ horizontalSlab n zMin zMax ↔ zMin ≤ y (Fin.last n) ∧ y (Fin.last n) ≤ zMax := Iff.rfl

/-- Closedness of `horizontalSlab`. -/
theorem isClosed_horizontalSlab (n : ℕ) (zMin zMax : ℝ) :
    IsClosed (horizontalSlab n zMin zMax) :=
  (isClosed_le continuous_const (EuclideanSpace.proj (Fin.last n)).continuous).inter
    (isClosed_le (EuclideanSpace.proj (Fin.last n)).continuous continuous_const)

/-- Measurability of `horizontalSlab`. -/
theorem measurableSet_horizontalSlab (n : ℕ) (zMin zMax : ℝ) :
    MeasurableSet (horizontalSlab n zMin zMax) :=
  (isClosed_horizontalSlab n zMin zMax).measurableSet

/-- Open horizontal slab $\{y \in \mathbb{R}^{n+1} : z_{\min} < y_n < z_{\max}\}$. -/
def openHorizontalSlab (n : ℕ) (zMin zMax : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {y | zMin < y (Fin.last n) ∧ y (Fin.last n) < zMax}

/-- Definitional expansion of `openHorizontalSlab`. -/
theorem openHorizontalSlab_def (n : ℕ) (zMin zMax : ℝ) :
    openHorizontalSlab n zMin zMax =
      {y | zMin < y (Fin.last n) ∧ y (Fin.last n) < zMax} := by rfl

/-- Membership characterization for `openHorizontalSlab`. -/
@[simp, grind =]
theorem mem_openHorizontalSlab_iff {n : ℕ} {zMin zMax : ℝ} {y : EuclideanSpace ℝ (Fin (n + 1))} :
    y ∈ openHorizontalSlab n zMin zMax ↔ zMin < y (Fin.last n) ∧ y (Fin.last n) < zMax := Iff.rfl

/-- Openness of `openHorizontalSlab`. -/
theorem isOpen_openHorizontalSlab (n : ℕ) (zMin zMax : ℝ) :
    IsOpen (openHorizontalSlab n zMin zMax) :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last n)).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (Fin.last n)).continuous continuous_const)

/-- Measurability of `openHorizontalSlab`. -/
theorem measurableSet_openHorizontalSlab (n : ℕ) (zMin zMax : ℝ) :
    MeasurableSet (openHorizontalSlab n zMin zMax) :=
  (isOpen_openHorizontalSlab n zMin zMax).measurableSet

/-- Closed vertical cylinder in $\mathbb{R}^{n+1}$ with horizontal center `axisCenter`, horizontal
radius `radius`, and vertical height interval `[zMin, zMax]`. -/
@[ext]
structure ClosedCylinder (n : ℕ) where
  /-- Center of the horizontal disk cross-section in $\mathbb{R}^n$. -/
  axisCenter : EuclideanSpace ℝ (Fin n)
  /-- Radius of the horizontal disk cross-section. -/
  radius : ℝ
  /-- Lower vertical height bound. -/
  zMin : ℝ
  /-- Upper vertical height bound. -/
  zMax : ℝ

namespace ClosedCylinder

/-- Underlying closed subset of $\mathbb{R}^{n+1}$ cut out by a `ClosedCylinder`. -/
def carrier {n : ℕ} (P : ClosedCylinder n) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {y | dist y.initCoords P.axisCenter ≤ P.radius ∧ P.zMin ≤ y (Fin.last n) ∧
    y (Fin.last n) ≤ P.zMax}

/-- Definitional expansion of `ClosedCylinder.carrier`. -/
theorem carrier_def {n : ℕ} (P : ClosedCylinder n) :
    P.carrier = {y | dist y.initCoords P.axisCenter ≤ P.radius ∧ P.zMin ≤ y (Fin.last n) ∧
      y (Fin.last n) ≤ P.zMax} := by rfl

/-- Membership characterization for `ClosedCylinder.carrier`. -/
@[simp, grind =]
theorem mem_carrier_iff {n : ℕ} {P : ClosedCylinder n} {y : EuclideanSpace ℝ (Fin (n + 1))} :
    y ∈ P.carrier ↔ dist y.initCoords P.axisCenter ≤ P.radius ∧ P.zMin ≤ y (Fin.last n) ∧
      y (Fin.last n) ≤ P.zMax := Iff.rfl

/-- Closedness of `ClosedCylinder.carrier`. -/
theorem isClosed_carrier {n : ℕ} (P : ClosedCylinder n) : IsClosed P.carrier := by
  have h1 : IsClosed {y : EuclideanSpace ℝ (Fin (n + 1)) |
      dist y.initCoords P.axisCenter ≤ P.radius} :=
    isClosed_le (EuclideanSpace.lipschitzWith_initCoords.continuous.dist continuous_const)
      continuous_const
  exact h1.inter (isClosed_horizontalSlab n P.zMin P.zMax)

/-- Measurability of `ClosedCylinder.carrier`. -/
theorem measurableSet_carrier {n : ℕ} (P : ClosedCylinder n) : MeasurableSet P.carrier :=
  P.isClosed_carrier.measurableSet

/-- Every point of `P.carrier` lies in the horizontal slab `[P.zMin, P.zMax]`. -/
theorem carrier_subset_horizontalSlab {n : ℕ} (P : ClosedCylinder n) :
    P.carrier ⊆ horizontalSlab n P.zMin P.zMax := fun _ hy ↦ hy.2

/-- Every point `y ∈ P.carrier` lies in `Metric.closedBall x₀ R_tot` whenever
`x₀.initCoords = P.axisCenter`, `P.radius ≤ R_horiz`, `|P.zMin - x₀_last| ≤ R_vert`,
`|P.zMax - x₀_last| ≤ R_vert`, and `R_horiz ^ 2 + R_vert ^ 2 ≤ R_tot ^ 2`. -/
theorem carrier_subset_closedBall {n : ℕ} (P : ClosedCylinder n)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀.initCoords = P.axisCenter)
    {R_horiz R_vert R_tot : ℝ} (hRh : P.radius ≤ R_horiz)
    (hRv_min : |P.zMin - x₀ (Fin.last n)| ≤ R_vert)
    (hRv_max : |P.zMax - x₀ (Fin.last n)| ≤ R_vert)
    (hR_tot : R_horiz ^ 2 + R_vert ^ 2 ≤ R_tot ^ 2) (hR_nonneg : 0 ≤ R_tot) :
    P.carrier ⊆ Metric.closedBall x₀ R_tot := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hR_nonneg, ← dist_eq_norm]
  have hdist_sq : dist y x₀ ^ 2 =
      dist y.initCoords x₀.initCoords ^ 2 + (y (Fin.last n) - x₀ (Fin.last n)) ^ 2 := by
    conv_lhs =>
      rw [← EuclideanSpace.snocCoords_initCoords_last y,
        ← EuclideanSpace.snocCoords_initCoords_last x₀]
    exact EuclideanSpace.dist_sq_snocCoords y.initCoords x₀.initCoords
      (y (Fin.last n)) (x₀ (Fin.last n))
  rw [hdist_sq, hx₀]
  have h1 : dist y.initCoords P.axisCenter ≤ R_horiz :=
    (mem_carrier_iff.mp hy).1.trans hRh
  have h2 : |y (Fin.last n) - x₀ (Fin.last n)| ≤ R_vert := by
    rcases (mem_carrier_iff.mp hy).2 with ⟨hmin, hmax⟩
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hRv_min).1], by linarith [(abs_le.mp hRv_max).2]⟩
  have hsq1 : dist y.initCoords P.axisCenter ^ 2 ≤ R_horiz ^ 2 :=
    sq_le_sq' (by linarith [dist_nonneg (x := y.initCoords) (y := P.axisCenter)]) h1
  have hsq2 : (y (Fin.last n) - x₀ (Fin.last n)) ^ 2 ≤ R_vert ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (y (Fin.last n) - x₀ (Fin.last n))]) h2
  nlinarith

end ClosedCylinder

end CylindersAndSlabs

end Papers.arxiv_2509_26547

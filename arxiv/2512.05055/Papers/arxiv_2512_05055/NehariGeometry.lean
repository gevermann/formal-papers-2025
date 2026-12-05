module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "A Nehari
   manifold method for nonvariational problems", arXiv:2512.05055,
   https://arxiv.org/abs/2512.05055. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2512_05055.NonlinearAlternative

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Sequences

/-!
# Section 2.1: Radial Energy Functional and Nehari-Type Manifold Geometry

This module formalizes the geometric framework of Section 2.1 of Radu Precup and Andrei Stan,
*A Nehari manifold method for nonvariational problems* (`arXiv:2512.05055`), proved under standard
Lean axioms: cone spheres $K_\rho$, annular intervals and conical annuli $K_{rR}$, the radial
energy functional $\mathcal{E}(v)(t)$ and its derivative, the unique-radial-maximum hypothesis and
continuous maximizer $v \mapsto t_v$, the Nehari sublevel set $U$, closed sublevel set $D$, and
manifold $U_b$, norm localization, potential vanishing on $U_b$, and the relative frontier of $U$
inside $K$.

## Main declarations

- `coneSphere`, `annularInterval`, `openAnnularInterval`, `conicalAnnulus`.
- `radialEnergy`, `continuousOn_radialEnergy`, `hasDerivWithinAt_radialEnergy`,
  `hasDerivAt_radialEnergy`.
- `HasUniqueRadialMax`, `radialMaxPoint`, `continuousOn_radialMaxPoint`.
- `nehariSublevelSet`, `nehariManifold`, `nehariClosedSublevelSet`,
  `potential_eq_zero_of_mem_nehariManifold`.
- `isOpen_preimage_nehariSublevelSet`, `closure_nehariSublevelSet_eq`,
  `closure_diff_nehariSublevelSet_eq`, `frontier_preimage_nehariSublevelSet_eq`.

## Source correspondence (`sn-article.tex`)

- Lines 363–398: `coneSphere`, `annularInterval`, `openAnnularInterval`, `conicalAnnulus`,
  `radialEnergy`, `hasDerivWithinAt_radialEnergy`, `hasDerivAt_radialEnergy`.
- Lines 400–407 (`(h1)`): `HasUniqueRadialMax`, `radialMaxPoint`.
- Lines 409–441 (`\label{l1}`): `continuousOn_radialMaxPoint`.
- Lines 443–461 (`\label{r0}`): `nehariSublevelSet`, `nehariManifold`,
  `norm_mem_Ioo_of_mem_nehariManifold`, `nehariManifold_subset_conicalAnnulus`,
  `isMaxOn_radialEnergy_of_mem_nehariManifold`.
- Lines 463–476 (`\label{r1}`): `potential_eq_zero_of_mem_nehariManifold`.
- Lines 478–557 (`\label{l2}`): `zero_mem_nehariSublevelSet`, `nehariSublevelSet_subset_cone`,
  `isBounded_nehariSublevelSet`, `isOpen_preimage_nehariSublevelSet`,
  `closure_nehariSublevelSet_eq`, `closure_diff_nehariSublevelSet_eq`,
  `frontier_preimage_nehariSublevelSet_eq`.

-/

public section

namespace Papers.arxiv_2512_05055

open Filter MeasureTheory Set Topology

/-! ### 1. Cone Spheres, Annular Intervals, and Conical Annuli -/

section NormedGroup
variable {X : Type*} [NormedAddCommGroup X]

/-- The cone sphere $K_\rho = \{v \in K : \|v\| = \rho\}$ of radius $\rho$ in $K$. -/
def coneSphere (K : Set X) (ρ : ℝ) : Set X := {v ∈ K | ‖v‖ = ρ}

lemma coneSphere_def (K : Set X) (ρ : ℝ) : coneSphere K ρ = {v ∈ K | ‖v‖ = ρ} := by rfl

@[simp, grind =] lemma mem_coneSphere_iff {K : Set X} {ρ : ℝ} {v : X} :
    v ∈ coneSphere K ρ ↔ v ∈ K ∧ ‖v‖ = ρ := by rfl

/-- Every element of `coneSphere K ρ` belongs to `K`. -/
lemma coneSphere_subset (K : Set X) (ρ : ℝ) : coneSphere K ρ ⊆ K := fun _ hv ↦ hv.1

/-- The cone sphere $K_\rho$ is closed whenever $K$ is closed. -/
lemma isClosed_coneSphere {K : Set X} (hK : IsClosed K) (ρ : ℝ) : IsClosed (coneSphere K ρ) :=
  hK.inter (isClosed_eq continuous_norm continuous_const)

/-- Conical annular set $K_{rR} = \{u \in K : r \le \|u\| \le R\}$ allowing $R = \infty$. -/
def conicalAnnulus (K : Set X) (r : ℝ) (R : EReal) : Set X :=
  {u ∈ K | r ≤ ‖u‖ ∧ (‖u‖ : EReal) ≤ R}

lemma conicalAnnulus_def (K : Set X) (r : ℝ) (R : EReal) :
    conicalAnnulus K r R = {u ∈ K | r ≤ ‖u‖ ∧ (‖u‖ : EReal) ≤ R} := by rfl

@[simp, grind =] lemma mem_conicalAnnulus_iff {K : Set X} {r : ℝ} {R : EReal} {u : X} :
    u ∈ conicalAnnulus K r R ↔ u ∈ K ∧ r ≤ ‖u‖ ∧ (‖u‖ : EReal) ≤ R := by rfl

@[simp] lemma conicalAnnulus_zero_coe (K : Set X) (R' : ℝ) :
    conicalAnnulus K 0 (R' : EReal) = {u ∈ K | ‖u‖ ≤ R'} := by ext u; simp [conicalAnnulus_def]

@[simp] lemma conicalAnnulus_top (K : Set X) (r : ℝ) :
    conicalAnnulus K r ⊤ = {u ∈ K | r ≤ ‖u‖} := by ext u; simp [conicalAnnulus_def]

/-- Specialization of `conicalAnnulus` when $r = 0$ and $R = \infty$: $K_{0\infty} = K$. -/
lemma conicalAnnulus_zero_top (K : Set X) : conicalAnnulus K 0 ⊤ = K := by simp

end NormedGroup

/-- Closed radial interval $\{t \in \mathbb{R} : r \le t \text{ and } t \le R\}$ allowing
$R = \infty$ (`⊤ : EReal`). -/
def annularInterval (r : ℝ) (R : EReal) : Set ℝ := {t : ℝ | r ≤ t ∧ (t : EReal) ≤ R}

lemma annularInterval_def (r : ℝ) (R : EReal) :
    annularInterval r R = {t : ℝ | r ≤ t ∧ (t : EReal) ≤ R} := by rfl

@[simp, grind =] lemma mem_annularInterval_iff {r : ℝ} {R : EReal} {t : ℝ} :
    t ∈ annularInterval r R ↔ r ≤ t ∧ (t : EReal) ≤ R := by rfl

@[simp] lemma annularInterval_coe (r R' : ℝ) : annularInterval r (R' : EReal) = Set.Icc r R' := by
  ext t; simp [annularInterval_def]

@[simp] lemma annularInterval_top (r : ℝ) : annularInterval r ⊤ = Set.Ici r := by
  ext t; simp [annularInterval_def]

/-- Open radial interval $\{t \in \mathbb{R} : r < t \text{ and } t < R\}$ allowing $R = \infty$
(`⊤ : EReal`). -/
def openAnnularInterval (r : ℝ) (R : EReal) : Set ℝ := {t : ℝ | r < t ∧ (t : EReal) < R}

lemma openAnnularInterval_def (r : ℝ) (R : EReal) :
    openAnnularInterval r R = {t : ℝ | r < t ∧ (t : EReal) < R} := by rfl

@[simp, grind =] lemma mem_openAnnularInterval_iff {r : ℝ} {R : EReal} {t : ℝ} :
    t ∈ openAnnularInterval r R ↔ r < t ∧ (t : EReal) < R := by rfl

@[simp] lemma openAnnularInterval_coe (r R' : ℝ) :
    openAnnularInterval r (R' : EReal) = Set.Ioo r R' := by ext t; simp [openAnnularInterval_def]

@[simp] lemma openAnnularInterval_top (r : ℝ) :
    openAnnularInterval r ⊤ = Set.Ioi r := by ext t; simp [openAnnularInterval_def]

/-- Inclusion of `openAnnularInterval` into `annularInterval`. -/
lemma openAnnularInterval_subset_annularInterval (r : ℝ) (R : EReal) :
    openAnnularInterval r R ⊆ annularInterval r R := fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩

/-- Every `openAnnularInterval` is an open subset of $\mathbb{R}$. -/
lemma isOpen_openAnnularInterval (r : ℝ) (R : EReal) : IsOpen (openAnnularInterval r R) := by
  induction R with
  | bot => exact (show openAnnularInterval r ⊥ = ∅ by ext t; simp) ▸ isOpen_empty
  | coe R' => exact openAnnularInterval_coe r R' ▸ isOpen_Ioo
  | top => exact openAnnularInterval_top r ▸ isOpen_Ioi

/-! ### 2. Radial Energy Functional, Continuity, and Differentiation -/

section RadialDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For any nondegenerate cone $K$ and $\rho > 0$, the cone sphere $K_\rho$ is nonempty. -/
lemma coneSphere_nonempty {K : Set X} (hK : IsNondegenerateCone K) {ρ : ℝ} (hρ : 0 < ρ) :
    (coneSphere K ρ).Nonempty := by
  obtain ⟨w, hwK, hw0⟩ := hK.diff_zero_nonempty
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (mem_singleton_iff.not.mp hw0)
  refine ⟨(ρ / ‖w‖) • w, mem_coneSphere_iff.mpr ⟨hK.smul_mem (div_pos hρ hw_pos).le hwK, ?_⟩⟩
  rw [norm_smul, Real.norm_of_nonneg (div_pos hρ hw_pos).le, div_mul_cancel₀ _ hw_pos.ne']

/-- Radial normalization $u / \|u\|$ of a nonzero cone element lies in $K_1$. -/
lemma norm_inv_smul_mem_coneSphere {K : Set X} (hK : IsNondegenerateCone K) {u : X} (huK : u ∈ K)
    (hu0 : u ≠ 0) : ‖u‖⁻¹ • u ∈ coneSphere K 1 := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  refine mem_coneSphere_iff.mpr ⟨hK.smul_mem (inv_pos.mpr hu_pos).le huK, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hu_pos).le, inv_mul_cancel₀ hu_pos.ne']

/-- The nonvariational radial energy functional in direction $v$:
$\mathcal{E}(v)(t) = \int_0^t \mathcal{F}(T(s v), s v, v)\,ds$. -/
noncomputable def radialEnergy (F : X → X → X → ℝ) (T : X → X) (v : X) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, F (T (s • v)) (s • v) v

lemma radialEnergy_def (F : X → X → X → ℝ) (T : X → X) (v : X) (t : ℝ) :
    radialEnergy F T v t = ∫ s in (0 : ℝ)..t, F (T (s • v)) (s • v) v := by rfl

@[simp] lemma radialEnergy_zero (F : X → X → X → ℝ) (T : X → X) (v : X) :
    radialEnergy F T v 0 = 0 := intervalIntegral.integral_same

private lemma continuous_clamped_radialIntegrand {K : Set X} {F : X → X → X → ℝ} {T : X → X}
    (hK : IsNondegenerateCone K) (hTK : MapsTo T K K) (hT_cont : ContinuousOn T K)
    (hF_cont : ContinuousOn (fun p : X × X × X ↦ F p.1 p.2.1 p.2.2)
      (K ×ˢ (K ×ˢ coneSphere K 1))) :
    Continuous (fun q : ↥(coneSphere K 1 ×ˢ Set.Ici (0 : ℝ)) × ℝ ↦
      F (T (max q.2 0 • q.1.1.1)) (max q.2 0 • q.1.1.1) q.1.1.1) := by
  have hv_cont : Continuous (fun q : ↥(coneSphere K 1 ×ˢ Set.Ici (0 : ℝ)) × ℝ ↦ q.1.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hsv_cont : Continuous (fun q : ↥(coneSphere K 1 ×ˢ Set.Ici (0 : ℝ)) × ℝ ↦
      max q.2 0 • q.1.1.1) := (continuous_snd.max continuous_const).smul hv_cont
  have hsv_mem : ∀ q : ↥(coneSphere K 1 ×ˢ Set.Ici (0 : ℝ)) × ℝ, max q.2 0 • q.1.1.1 ∈ K :=
    fun q ↦ hK.smul_mem (le_max_right _ _) q.1.2.1.1
  exact hF_cont.comp_continuous
    ((hT_cont.comp_continuous hsv_cont hsv_mem).prodMk (hsv_cont.prodMk hv_cont))
    fun q ↦ ⟨hTK (hsv_mem q), hsv_mem q, q.1.2.1⟩

/-- Joint continuity of $(v, t) \mapsto \mathcal{E}(v)(t)$ on $K_1 \times [0, \infty)$. -/
theorem continuousOn_radialEnergy {K : Set X} {F : X → X → X → ℝ} {T : X → X}
    (hK : IsNondegenerateCone K) (hTK : MapsTo T K K) (hT_cont : ContinuousOn T K)
    (hF_cont : ContinuousOn (fun p : X × X × X ↦ F p.1 p.2.1 p.2.2)
      (K ×ˢ (K ×ˢ coneSphere K 1))) :
    ContinuousOn (fun p : X × ℝ ↦ radialEnergy F T p.1 p.2) (coneSphere K 1 ×ˢ Set.Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let f : ↥(coneSphere K 1 ×ˢ Set.Ici (0 : ℝ)) → ℝ → ℝ :=
    fun p s ↦ F (T (max s 0 • p.1.1)) (max s 0 • p.1.1) p.1.1
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := f)
    (s := fun p ↦ p.1.2) (continuous_clamped_radialIntegrand hK hTK hT_cont hF_cont)
    (continuous_snd.comp continuous_subtype_val)).congr fun p ↦
      intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le p.2.2] at hs; simp [f, max_eq_left hs.1]

/-- Right-sided derivative of $t \mapsto \mathcal{E}(v)(t)$ within $[0, \infty)$ at any
$t \ge 0$ for $v \in K_1$. -/
theorem hasDerivWithinAt_radialEnergy {K : Set X} {F : X → X → X → ℝ} {T : X → X}
    (hK : IsNondegenerateCone K) (hTK : MapsTo T K K) (hT_cont : ContinuousOn T K)
    (hF_cont : ContinuousOn (fun p : X × X × X ↦ F p.1 p.2.1 p.2.2)
      (K ×ˢ (K ×ˢ coneSphere K 1)))
    {v : X} (hv : v ∈ coneSphere K 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (radialEnergy F T v) (F (T (t • v)) (t • v) v) (Set.Ici 0) t := by
  let p₀ : ↥(coneSphere K 1 ×ˢ Set.Ici (0 : ℝ)) := ⟨(v, 0), hv, le_rfl⟩
  let g : ℝ → ℝ := fun s ↦ F (T (max s 0 • v)) (max s 0 • v) v
  have hg : Continuous g := (continuous_clamped_radialIntegrand hK hTK hT_cont hF_cont).comp
    ((continuous_const (y := p₀)).prodMk continuous_id)
  have hderiv : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  rw [show g t = F (T (t • v)) (t • v) v by simp [g, max_eq_left ht]] at hderiv
  refine hderiv.hasDerivWithinAt.congr (fun u hu ↦ intervalIntegral.integral_congr fun s hs ↦ ?_)
    (intervalIntegral.integral_congr fun s hs ↦ ?_)
  · rw [Set.uIcc_of_le hu] at hs; simp [g, max_eq_left hs.1]
  · rw [Set.uIcc_of_le ht] at hs; simp [g, max_eq_left hs.1]

/-- Two-sided derivative $\frac{d}{dt}\mathcal{E}(v)(t) = \mathcal{F}(T(tv), tv, v)$ at every
$t > 0$ for $v \in K_1$. -/
theorem hasDerivAt_radialEnergy {K : Set X} {F : X → X → X → ℝ} {T : X → X}
    (hK : IsNondegenerateCone K) (hTK : MapsTo T K K) (hT_cont : ContinuousOn T K)
    (hF_cont : ContinuousOn (fun p : X × X × X ↦ F p.1 p.2.1 p.2.2)
      (K ×ˢ (K ×ˢ coneSphere K 1)))
    {v : X} (hv : v ∈ coneSphere K 1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (radialEnergy F T v) (F (T (t • v)) (t • v) v) t :=
  (hasDerivWithinAt_radialEnergy hK hTK hT_cont hF_cont hv ht.le).hasDerivAt (Ici_mem_nhds ht)

/-! ### 3. Unique Radial Maximum Condition and Continuity of the Radial Maximizer -/

/-- Uniform interior unique-radial-maximum hypothesis on `[r, R]`: $0 \le r$ and there exist
$0 < r_0 < R_0 < \infty$ with $r \le r_0$ and $R_0 \le R$ such that for every $v \in K_1$,
$\mathcal{E}(v)$ attains a unique maximum $t_v$ on $[r, R]$, with $r_0 < t_v < R_0$. -/
def HasUniqueRadialMax (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ) (R : EReal) : Prop :=
  0 ≤ r ∧ ∃ r₀ R₀ : ℝ, 0 < r₀ ∧ r ≤ r₀ ∧ r₀ < R₀ ∧ (R₀ : EReal) ≤ R ∧
    ∀ v ∈ coneSphere K 1, ∃ t_v ∈ Set.Ioo r₀ R₀,
      IsMaxOn (radialEnergy F T v) (annularInterval r R) t_v ∧
      ∀ t ∈ annularInterval r R, IsMaxOn (radialEnergy F T v) (annularInterval r R) t → t = t_v

lemma hasUniqueRadialMax_def (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ) (R : EReal) :
    HasUniqueRadialMax K F T r R = (0 ≤ r ∧ ∃ r₀ R₀ : ℝ, 0 < r₀ ∧ r ≤ r₀ ∧ r₀ < R₀ ∧
      (R₀ : EReal) ≤ R ∧ ∀ v ∈ coneSphere K 1, ∃ t_v ∈ Set.Ioo r₀ R₀,
        IsMaxOn (radialEnergy F T v) (annularInterval r R) t_v ∧ ∀ t ∈ annularInterval r R,
          IsMaxOn (radialEnergy F T v) (annularInterval r R) t → t = t_v) := by rfl

@[simp, grind =] lemma hasUniqueRadialMax_iff {K : Set X} {F : X → X → X → ℝ} {T : X → X}
    {r : ℝ} {R : EReal} : HasUniqueRadialMax K F T r R ↔ 0 ≤ r ∧ ∃ r₀ R₀ : ℝ, 0 < r₀ ∧ r ≤ r₀ ∧
      r₀ < R₀ ∧ (R₀ : EReal) ≤ R ∧ ∀ v ∈ coneSphere K 1, ∃ t_v ∈ Set.Ioo r₀ R₀,
        IsMaxOn (radialEnergy F T v) (annularInterval r R) t_v ∧ ∀ t ∈ annularInterval r R,
          IsMaxOn (radialEnergy F T v) (annularInterval r R) t → t = t_v := by rfl

/-- When $0 < r < R' < \infty$, setting $r_0 = r$ and $R_0 = R'$ establishes `HasUniqueRadialMax`
from interior maximization on $(r, R')$. -/
lemma HasUniqueRadialMax.of_coe {K : Set X} {F : X → X → X → ℝ} {T : X → X} {r R' : ℝ}
    (hr : 0 < r) (hrR : r < R')
    (hmax : ∀ v ∈ coneSphere K 1, ∃ t_v ∈ Set.Ioo r R',
      IsMaxOn (radialEnergy F T v) (Set.Icc r R') t_v ∧
      ∀ t ∈ Set.Icc r R', IsMaxOn (radialEnergy F T v) (Set.Icc r R') t → t = t_v) :
    HasUniqueRadialMax K F T r (R' : EReal) := by
  refine ⟨hr.le, r, R', hr, le_rfl, hrR, le_rfl, fun v hv ↦ ?_⟩; simpa using hmax v hv

/-- Strict real inequality $r < R'$ extracted from `HasUniqueRadialMax` when $R = R' < \infty$. -/
lemma HasUniqueRadialMax.lt_of_coe {K : Set X} {F : X → X → X → ℝ} {T : X → X} {r R' : ℝ}
    (h : HasUniqueRadialMax K F T r (R' : EReal)) : r < R' := by
  obtain ⟨r₀, R₀, _, hrr₀, hr₀R₀, hR₀R, _⟩ := h.2
  exact lt_of_le_of_lt hrr₀ (lt_of_lt_of_le hr₀R₀ (EReal.coe_le_coe_iff.mp hR₀R))

/-- The unique maximizer $t_v$ of `radialEnergy F T v` on `annularInterval r R` when such a unique
maximizer exists, and $0$ otherwise. -/
noncomputable def radialMaxPoint (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ) (R : EReal)
    (v : X) : ℝ := by
  let _ := K; classical
  exact if h : ∃ t_v ∈ annularInterval r R, IsMaxOn (radialEnergy F T v) (annularInterval r R) t_v ∧
      ∀ t ∈ annularInterval r R, IsMaxOn (radialEnergy F T v) (annularInterval r R) t → t = t_v
    then Classical.choose h else 0

/-- The Nehari-type open sublevel set $U = \{t v : v \in K_1,\ 0 \le t < t_v\}$. -/
def nehariSublevelSet (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ) (R : EReal) : Set X :=
  {u | ∃ v ∈ coneSphere K 1, ∃ t : ℝ, 0 ≤ t ∧ t < radialMaxPoint K F T r R v ∧ u = t • v}

lemma nehariSublevelSet_def (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ) (R : EReal) :
    nehariSublevelSet K F T r R = {u | ∃ v ∈ coneSphere K 1, ∃ t : ℝ,
      0 ≤ t ∧ t < radialMaxPoint K F T r R v ∧ u = t • v} := by rfl

/-- The Nehari-type manifold $U_b = \{t_v v : v \in K_1\}$. -/
def nehariManifold (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ) (R : EReal) : Set X :=
  {u | ∃ v ∈ coneSphere K 1, u = radialMaxPoint K F T r R v • v}

lemma nehariManifold_def (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ) (R : EReal) :
    nehariManifold K F T r R =
      {u | ∃ v ∈ coneSphere K 1, u = radialMaxPoint K F T r R v • v} := by rfl

/-- The Nehari-type closed sublevel set $D = \{t v : v \in K_1,\ 0 \le t \le t_v\}$. -/
def nehariClosedSublevelSet (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ)
    (R : EReal) : Set X :=
  {u | ∃ v ∈ coneSphere K 1, ∃ t : ℝ, 0 ≤ t ∧ t ≤ radialMaxPoint K F T r R v ∧ u = t • v}

lemma nehariClosedSublevelSet_def (K : Set X) (F : X → X → X → ℝ) (T : X → X) (r : ℝ) (R : EReal) :
    nehariClosedSublevelSet K F T r R = {u | ∃ v ∈ coneSphere K 1, ∃ t : ℝ,
      0 ≤ t ∧ t ≤ radialMaxPoint K F T r R v ∧ u = t • v} := by rfl

/-- Nonemptiness of `nehariManifold` for any nondegenerate cone $K$. -/
lemma nehariManifold_nonempty {K : Set X} (hK : IsNondegenerateCone K) (F : X → X → X → ℝ)
    (T : X → X) (r : ℝ) (R : EReal) : (nehariManifold K F T r R).Nonempty := by
  obtain ⟨v, hv⟩ := coneSphere_nonempty hK zero_lt_one
  exact ⟨radialMaxPoint K F T r R v • v, v, hv, rfl⟩

end RadialDefs

section NehariProperties
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {F : X → X → X → ℝ} {T : X → X} {r : ℝ} {R : EReal}

/-- Lower-endpoint nonnegativity $0 \le r$ extracted from `HasUniqueRadialMax`. -/
lemma HasUniqueRadialMax.nonneg_left (h : HasUniqueRadialMax K F T r R) : 0 ≤ r := h.1

/-- Strict endpoint inequality $(r : \overline{\mathbb{R}}) < R$ from `HasUniqueRadialMax`. -/
lemma HasUniqueRadialMax.coe_lt (h : HasUniqueRadialMax K F T r R) : (r : EReal) < R := by
  obtain ⟨r₀, R₀, _, hrr₀, hr₀R₀, hR₀R, _⟩ := h.2
  exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hrr₀)
    (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hr₀R₀) hR₀R)

/-- Fallback value $0$ of `radialMaxPoint` when no unique maximizer exists on `[r, R]`. -/
lemma radialMaxPoint_eq_zero_of_not_exists {v : X}
    (hnot : ¬ ∃ t_v ∈ annularInterval r R,
      IsMaxOn (radialEnergy F T v) (annularInterval r R) t_v ∧
      ∀ t ∈ annularInterval r R, IsMaxOn (radialEnergy F T v) (annularInterval r R) t → t = t_v) :
    radialMaxPoint K F T r R v = 0 := by
  dsimp only [radialMaxPoint]; split_ifs; rfl

/-- Specification of `radialMaxPoint` whenever a unique maximizer exists on `[r, R]`. -/
lemma radialMaxPoint_spec_of_exists {v : X}
    (hex : ∃ t_v ∈ annularInterval r R,
      IsMaxOn (radialEnergy F T v) (annularInterval r R) t_v ∧
      ∀ t ∈ annularInterval r R, IsMaxOn (radialEnergy F T v) (annularInterval r R) t → t = t_v) :
    radialMaxPoint K F T r R v ∈ annularInterval r R ∧
      IsMaxOn (radialEnergy F T v) (annularInterval r R) (radialMaxPoint K F T r R v) ∧
      ∀ t ∈ annularInterval r R,
        IsMaxOn (radialEnergy F T v) (annularInterval r R) t → t = radialMaxPoint K F T r R v := by
  have heq : radialMaxPoint K F T r R v = Classical.choose hex := by
    dsimp only [radialMaxPoint]; split_ifs; rfl
  exact heq ▸ Classical.choose_spec hex

/-- Characterization of `radialMaxPoint` on any witness $(r_0, R_0)$ of `HasUniqueRadialMax`. -/
lemma radialMaxPoint_mem_Ioo {r₀ R₀ : ℝ} (hrr₀ : r ≤ r₀) (hR₀R : (R₀ : EReal) ≤ R) {v : X}
    (hv_max : ∃ t_v ∈ Set.Ioo r₀ R₀,
      IsMaxOn (radialEnergy F T v) (annularInterval r R) t_v ∧
      ∀ t ∈ annularInterval r R, IsMaxOn (radialEnergy F T v) (annularInterval r R) t → t = t_v) :
    radialMaxPoint K F T r R v ∈ Set.Ioo r₀ R₀ := by
  obtain ⟨t_v, htv_Ioo, htv_max, htv_uniq⟩ := hv_max
  have htv_ann : t_v ∈ annularInterval r R :=
    ⟨hrr₀.trans htv_Ioo.1.le, (EReal.coe_le_coe_iff.mpr htv_Ioo.2.le).trans hR₀R⟩
  have hspec := radialMaxPoint_spec_of_exists (K := K) ⟨t_v, htv_ann, htv_max, htv_uniq⟩
  rwa [← hspec.2.2 t_v htv_ann htv_max]

/-- Uniform interior bounds $r_0 < t_v < R_0$ for `radialMaxPoint` across $v \in K_1$. -/
lemma HasUniqueRadialMax.exists_bounds (h1 : HasUniqueRadialMax K F T r R) :
    ∃ r₀ R₀ : ℝ, 0 < r₀ ∧ r ≤ r₀ ∧ r₀ < R₀ ∧ (R₀ : EReal) ≤ R ∧
      ∀ v ∈ coneSphere K 1, radialMaxPoint K F T r R v ∈ Set.Ioo r₀ R₀ := by
  obtain ⟨r₀, R₀, hr₀, hrr₀, hr₀R₀, hR₀R, hmax⟩ := h1.2
  exact ⟨r₀, R₀, hr₀, hrr₀, hr₀R₀, hR₀R, fun v hv ↦ radialMaxPoint_mem_Ioo hrr₀ hR₀R (hmax v hv)⟩

/-- Strict positivity $0 < t_v$ of `radialMaxPoint` for every $v \in K_1$. -/
lemma radialMaxPoint_pos (h1 : HasUniqueRadialMax K F T r R) {v : X} (hv : v ∈ coneSphere K 1) :
    0 < radialMaxPoint K F T r R v := by
  obtain ⟨r₀, _, hr₀, _, _, _, hmem⟩ := h1.exists_bounds
  exact hr₀.trans (hmem v hv).1

/-- Under `HasUniqueRadialMax`, `radialMaxPoint` belongs to `openAnnularInterval r R`. -/
lemma radialMaxPoint_mem_openAnnularInterval (h1 : HasUniqueRadialMax K F T r R) {v : X}
    (hv : v ∈ coneSphere K 1) : radialMaxPoint K F T r R v ∈ openAnnularInterval r R := by
  obtain ⟨r₀, R₀, _, hrr₀, _, hR₀R, hmem⟩ := h1.exists_bounds
  have hIoo := hmem v hv
  exact ⟨lt_of_le_of_lt hrr₀ hIoo.1, lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hIoo.2) hR₀R⟩

/-- Under `HasUniqueRadialMax`, `radialMaxPoint` belongs to `annularInterval r R`. -/
lemma radialMaxPoint_mem_annularInterval (h1 : HasUniqueRadialMax K F T r R) {v : X}
    (hv : v ∈ coneSphere K 1) : radialMaxPoint K F T r R v ∈ annularInterval r R :=
  openAnnularInterval_subset_annularInterval r R (radialMaxPoint_mem_openAnnularInterval h1 hv)

private lemma radialMaxPoint_spec (h1 : HasUniqueRadialMax K F T r R) {v : X}
    (hv : v ∈ coneSphere K 1) :
    radialMaxPoint K F T r R v ∈ annularInterval r R ∧
      IsMaxOn (radialEnergy F T v) (annularInterval r R) (radialMaxPoint K F T r R v) ∧
      ∀ t ∈ annularInterval r R,
        IsMaxOn (radialEnergy F T v) (annularInterval r R) t → t = radialMaxPoint K F T r R v := by
  obtain ⟨r₀, R₀, _, hrr₀, _, hR₀R, hmax⟩ := h1.2
  obtain ⟨t_v, htv_Ioo, htv_max, htv_uniq⟩ := hmax v hv
  exact radialMaxPoint_spec_of_exists
    ⟨t_v, ⟨hrr₀.trans htv_Ioo.1.le, (EReal.coe_le_coe_iff.mpr htv_Ioo.2.le).trans hR₀R⟩,
      htv_max, htv_uniq⟩

/-- Under `HasUniqueRadialMax`, `radialMaxPoint` maximizes `radialEnergy F T v` on `[r, R]`. -/
lemma isMaxOn_radialMaxPoint (h1 : HasUniqueRadialMax K F T r R) {v : X}
    (hv : v ∈ coneSphere K 1) :
    IsMaxOn (radialEnergy F T v) (annularInterval r R) (radialMaxPoint K F T r R v) :=
  (radialMaxPoint_spec h1 hv).2.1

/-- Under `HasUniqueRadialMax`, `radialMaxPoint` maximizes `radialEnergy F T v` on `(r, R)`. -/
lemma isMaxOn_openAnnularInterval_radialMaxPoint (h1 : HasUniqueRadialMax K F T r R) {v : X}
    (hv : v ∈ coneSphere K 1) :
    IsMaxOn (radialEnergy F T v) (openAnnularInterval r R) (radialMaxPoint K F T r R v) :=
  (isMaxOn_radialMaxPoint h1 hv).of_subset (openAnnularInterval_subset_annularInterval r R)

/-- Uniqueness of `radialMaxPoint` among maximizers of `radialEnergy F T v` on `[r, R]`. -/
lemma radialMaxPoint_unique (h1 : HasUniqueRadialMax K F T r R) {v : X} (hv : v ∈ coneSphere K 1)
    {t : ℝ} (ht : t ∈ annularInterval r R)
    (ht_max : IsMaxOn (radialEnergy F T v) (annularInterval r R) t) :
    t = radialMaxPoint K F T r R v := (radialMaxPoint_spec h1 hv).2.2 t ht ht_max

/-- Equivalence characterizing `radialMaxPoint K F T r R v` as the unique maximizer on `[r, R]`. -/
lemma eq_radialMaxPoint_iff (h1 : HasUniqueRadialMax K F T r R) {v : X} (hv : v ∈ coneSphere K 1)
    {t : ℝ} :
    t = radialMaxPoint K F T r R v ↔
      t ∈ annularInterval r R ∧ IsMaxOn (radialEnergy F T v) (annularInterval r R) t :=
  ⟨fun h ↦ h ▸ ⟨radialMaxPoint_mem_annularInterval h1 hv, isMaxOn_radialMaxPoint h1 hv⟩,
    fun ⟨ht, ht_max⟩ ↦ radialMaxPoint_unique h1 hv ht ht_max⟩

/-! ### 4. Nehari-Type Sublevel Set, Manifold, and Localization -/

@[simp, grind =] lemma mem_nehariSublevelSet_iff {u : X} :
    u ∈ nehariSublevelSet K F T r R ↔
      ∃ v ∈ coneSphere K 1, ∃ t : ℝ, 0 ≤ t ∧ t < radialMaxPoint K F T r R v ∧ u = t • v := by rfl

@[simp, grind =] lemma mem_nehariManifold_iff {u : X} :
    u ∈ nehariManifold K F T r R ↔
      ∃ v ∈ coneSphere K 1, u = radialMaxPoint K F T r R v • v := by rfl

@[simp, grind =] lemma mem_nehariClosedSublevelSet_iff {u : X} :
    u ∈ nehariClosedSublevelSet K F T r R ↔
      ∃ v ∈ coneSphere K 1, ∃ t : ℝ, 0 ≤ t ∧ t ≤ radialMaxPoint K F T r R v ∧ u = t • v := by rfl

/-- Norm characterization of `nehariManifold`: $u \in U_b$ iff $u \in K \setminus \{0\}$ and
$\|u\| = t_{u / \|u\|}$. -/
theorem mem_nehariManifold_iff_norm (hK : IsNondegenerateCone K) (h1 : HasUniqueRadialMax K F T r R)
    {u : X} :
    u ∈ nehariManifold K F T r R ↔
      u ∈ K ∧ u ≠ 0 ∧ ‖u‖ = radialMaxPoint K F T r R (‖u‖⁻¹ • u) := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    have htv_pos : 0 < radialMaxPoint K F T r R v := radialMaxPoint_pos h1 hv
    have hnorm : ‖radialMaxPoint K F T r R v • v‖ = radialMaxPoint K F T r R v := by
      rw [norm_smul, Real.norm_of_nonneg htv_pos.le, hv.2, mul_one]
    refine ⟨hK.smul_mem htv_pos.le hv.1, fun h0 ↦ ?_, ?_⟩
    · rw [h0, norm_zero] at hnorm; exact htv_pos.ne hnorm
    · rw [hnorm, inv_smul_smul₀ htv_pos.ne']
  · rintro ⟨huK, hu0, hnorm⟩
    exact ⟨‖u‖⁻¹ • u, norm_inv_smul_mem_coneSphere hK huK hu0,
      by rw [← hnorm, smul_inv_smul₀ (norm_ne_zero_iff.mpr hu0)]⟩

/-- Origin membership $0 \in U$ under `IsNondegenerateCone` and `HasUniqueRadialMax`. -/
theorem zero_mem_nehariSublevelSet (hK : IsNondegenerateCone K)
    (h1 : HasUniqueRadialMax K F T r R) : (0 : X) ∈ nehariSublevelSet K F T r R := by
  obtain ⟨v, hv⟩ := coneSphere_nonempty hK zero_lt_one
  exact ⟨v, hv, 0, le_rfl, radialMaxPoint_pos h1 hv, (zero_smul ℝ v).symm⟩

/-- Norm characterization of `nehariSublevelSet`: $u \in U$ iff $u \in K$ and either $u = 0$ or
$\|u\| < t_{u / \|u\|}$. -/
theorem mem_nehariSublevelSet_iff_norm (hK : IsNondegenerateCone K)
    (h1 : HasUniqueRadialMax K F T r R) {u : X} :
    u ∈ nehariSublevelSet K F T r R ↔
      u ∈ K ∧ (u = 0 ∨ ‖u‖ < radialMaxPoint K F T r R (‖u‖⁻¹ • u)) := by
  constructor
  · rintro ⟨v, hv, t, ht_nn, ht_lt, rfl⟩
    refine ⟨hK.smul_mem ht_nn hv.1, ?_⟩
    rcases eq_or_lt_of_le ht_nn with rfl | ht_pos
    · exact Or.inl (zero_smul ℝ v)
    · have hnorm : ‖t • v‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hv.2, mul_one]
      exact Or.inr (by rwa [hnorm, inv_smul_smul₀ ht_pos.ne'])
  · rintro ⟨huK, rfl | hlt⟩
    · exact zero_mem_nehariSublevelSet hK h1
    · classical exact if hu0 : u = 0 then hu0.symm ▸ zero_mem_nehariSublevelSet hK h1
        else ⟨‖u‖⁻¹ • u, norm_inv_smul_mem_coneSphere hK huK hu0, ‖u‖, norm_nonneg u, hlt,
          (smul_inv_smul₀ (norm_ne_zero_iff.mpr hu0) u).symm⟩

/-- Norm characterization of `nehariClosedSublevelSet`: $u \in D$ iff $u \in K$ and either $u = 0$
or $\|u\| \le t_{u / \|u\|}$. -/
theorem mem_nehariClosedSublevelSet_iff_norm (hK : IsNondegenerateCone K)
    (h1 : HasUniqueRadialMax K F T r R) {u : X} :
    u ∈ nehariClosedSublevelSet K F T r R ↔
      u ∈ K ∧ (u = 0 ∨ ‖u‖ ≤ radialMaxPoint K F T r R (‖u‖⁻¹ • u)) := by
  have h0D : (0 : X) ∈ nehariClosedSublevelSet K F T r R := by
    obtain ⟨v, hv, t, ht_nn, ht_lt, h0⟩ := zero_mem_nehariSublevelSet hK h1
    exact ⟨v, hv, t, ht_nn, ht_lt.le, h0⟩
  constructor
  · rintro ⟨v, hv, t, ht_nn, ht_le, rfl⟩
    refine ⟨hK.smul_mem ht_nn hv.1, ?_⟩
    rcases eq_or_lt_of_le ht_nn with rfl | ht_pos
    · exact Or.inl (zero_smul ℝ v)
    · have hnorm : ‖t • v‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hv.2, mul_one]
      exact Or.inr (by rwa [hnorm, inv_smul_smul₀ ht_pos.ne'])
  · rintro ⟨huK, rfl | hle⟩
    · exact h0D
    · classical exact if hu0 : u = 0 then hu0.symm ▸ h0D
        else ⟨‖u‖⁻¹ • u, norm_inv_smul_mem_coneSphere hK huK hu0, ‖u‖, norm_nonneg u, hle,
          (smul_inv_smul₀ (norm_ne_zero_iff.mpr hu0) u).symm⟩

/-- Norm localization $r \le r_0 < \|u\| < R_0 \le R$ for every $u \in U_b$. -/
theorem norm_mem_Ioo_of_mem_nehariManifold (h1 : HasUniqueRadialMax K F T r R) {u : X}
    (hu : u ∈ nehariManifold K F T r R) :
    ∃ r₀ R₀ : ℝ, 0 < r₀ ∧ r ≤ r₀ ∧ r₀ < ‖u‖ ∧ ‖u‖ < R₀ ∧ (R₀ : EReal) ≤ R := by
  obtain ⟨v, hv, rfl⟩ := hu
  obtain ⟨r₀, R₀, hr₀, hrr₀, _, hR₀R, hmem⟩ := h1.exists_bounds
  have hIoo := hmem v hv
  have hnorm : ‖radialMaxPoint K F T r R v • v‖ = radialMaxPoint K F T r R v := by
    rw [norm_smul, Real.norm_of_nonneg (hr₀.trans hIoo.1).le, hv.2, mul_one]
  rw [hnorm]; exact ⟨r₀, R₀, hr₀, hrr₀, hIoo.1, hIoo.2, hR₀R⟩

/-- Every $u \in U_b$ has norm strictly inside `openAnnularInterval r R`. -/
theorem norm_mem_openAnnularInterval_of_mem_nehariManifold (h1 : HasUniqueRadialMax K F T r R)
    {u : X} (hu : u ∈ nehariManifold K F T r R) : ‖u‖ ∈ openAnnularInterval r R := by
  obtain ⟨r₀, R₀, _, hrr₀, hlt₁, hlt₂, hR₀R⟩ := norm_mem_Ioo_of_mem_nehariManifold h1 hu
  exact ⟨lt_of_le_of_lt hrr₀ hlt₁, lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt₂) hR₀R⟩

/-- Inclusion of the Nehari-type manifold $U_b$ into the conical annulus $K_{rR}$. -/
theorem nehariManifold_subset_conicalAnnulus (hK : IsNondegenerateCone K)
    (h1 : HasUniqueRadialMax K F T r R) : nehariManifold K F T r R ⊆ conicalAnnulus K r R :=
  fun _ hu ↦ ⟨((mem_nehariManifold_iff_norm hK h1).mp hu).1,
    (norm_mem_openAnnularInterval_of_mem_nehariManifold h1 hu).1.le,
    (norm_mem_openAnnularInterval_of_mem_nehariManifold h1 hu).2.le⟩

/-- Every $u \in U_b$ maximizes the radial energy functional along $u / \|u\|$ over `[r, R]`. -/
theorem isMaxOn_radialEnergy_of_mem_nehariManifold (hK : IsNondegenerateCone K)
    (h1 : HasUniqueRadialMax K F T r R) {u : X} (hu : u ∈ nehariManifold K F T r R) :
    IsMaxOn (radialEnergy F T (‖u‖⁻¹ • u)) (annularInterval r R) ‖u‖ := by
  obtain ⟨huK, hu0, hnorm⟩ := (mem_nehariManifold_iff_norm hK h1).mp hu
  have hmax := isMaxOn_radialMaxPoint h1 (norm_inv_smul_mem_coneSphere hK huK hu0)
  rwa [← hnorm] at hmax

/-- Every $u \in U_b$ maximizes the radial energy functional along $u / \|u\|$ over `(r, R)`. -/
theorem isMaxOn_openAnnularInterval_of_mem_nehariManifold (hK : IsNondegenerateCone K)
    (h1 : HasUniqueRadialMax K F T r R) {u : X} (hu : u ∈ nehariManifold K F T r R) :
    IsMaxOn (radialEnergy F T (‖u‖⁻¹ • u)) (openAnnularInterval r R) ‖u‖ :=
  (isMaxOn_radialEnergy_of_mem_nehariManifold hK h1 hu).of_subset
    (openAnnularInterval_subset_annularInterval r R)

/-- The Nehari sublevel set $U$ is contained in $K$. -/
theorem nehariSublevelSet_subset_cone (hK : IsNondegenerateCone K) :
    nehariSublevelSet K F T r R ⊆ K := by
  rintro _ ⟨v, hv, t, ht_nn, _, rfl⟩; exact hK.smul_mem ht_nn hv.1

/-- The closed Nehari sublevel set $D$ is contained in $K$. -/
theorem nehariClosedSublevelSet_subset_cone (hK : IsNondegenerateCone K) :
    nehariClosedSublevelSet K F T r R ⊆ K := by
  rintro _ ⟨v, hv, t, ht_nn, _, rfl⟩; exact hK.smul_mem ht_nn hv.1

/-- Under `HasUniqueRadialMax`, the Nehari sublevel set $U$ is bounded. -/
theorem isBounded_nehariSublevelSet (h1 : HasUniqueRadialMax K F T r R) :
    Bornology.IsBounded (nehariSublevelSet K F T r R) := by
  obtain ⟨r₀, R₀, _, _, _, _, hmem⟩ := h1.exists_bounds
  refine (Metric.isBounded_ball (x := (0 : X)) (r := R₀)).subset ?_
  rintro _ ⟨v, hv, t, ht_nn, ht_lt, rfl⟩
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_nn, hv.2, mul_one]
  exact ht_lt.trans (hmem v hv).2

/-! ### 5. Continuity of the Maximizer and Relative Topology of the Sublevel Set -/

section NehariTopology

variable (hK : IsNondegenerateCone K) (hTK : MapsTo T K K) (hT_cont : ContinuousOn T K)
  (hF_cont : ContinuousOn (fun p : X × X × X ↦ F p.1 p.2.1 p.2.2) (K ×ˢ (K ×ˢ coneSphere K 1)))
  (h1 : HasUniqueRadialMax K F T r R)

include hK hTK hT_cont hF_cont h1

/-- Continuity of the radial maximizer mapping $v \mapsto t_v$ on the unit cone sphere $K_1$. -/
theorem continuousOn_radialMaxPoint : ContinuousOn (radialMaxPoint K F T r R) (coneSphere K 1) := by
  have hE_cont := continuousOn_radialEnergy hK hTK hT_cont hF_cont
  obtain ⟨r₀, R₀, hr₀, hrr₀, _, hR₀R, hmem⟩ := h1.exists_bounds
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u v₀ hu_tend
  have hu_val : Tendsto (fun k ↦ (u k).1) atTop (𝓝 v₀.1) :=
    (continuous_subtype_val.tendsto v₀).comp hu_tend
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hτ_mem : ∀ k, radialMaxPoint K F T r R (u (ns k)).1 ∈ Set.Icc r₀ R₀ := fun k ↦
    ⟨(hmem _ (u (ns k)).2).1.le, (hmem _ (u (ns k)).2).2.le⟩
  obtain ⟨t₀, ht₀_Icc, ms, hms, hτ_tend⟩ := isCompact_Icc.tendsto_subseq hτ_mem
  refine ⟨ms, ?_⟩
  let w : ℕ → X := fun k ↦ (u (ns (ms k))).1
  let τ : ℕ → ℝ := fun k ↦ radialMaxPoint K F T r R (w k)
  have hw_mem : ∀ k, w k ∈ coneSphere K 1 := fun k ↦ (u (ns (ms k))).2
  have hw_tend : Tendsto w atTop (𝓝 v₀.1) := hu_val.comp (hns.comp hms.tendsto_atTop)
  have ht₀_nn : 0 ≤ t₀ := hr₀.le.trans ht₀_Icc.1
  have ht₀_ann : t₀ ∈ annularInterval r R :=
    ⟨hrr₀.trans ht₀_Icc.1, (EReal.coe_le_coe_iff.mpr ht₀_Icc.2).trans hR₀R⟩
  have ht₀_max : IsMaxOn (radialEnergy F T v₀.1) (annularInterval r R) t₀ := fun t ht ↦ by
    have ht_nn : 0 ≤ t := h1.nonneg_left.trans ht.1
    have hleft : Tendsto (fun k ↦ radialEnergy F T (w k) t) atTop (𝓝 (radialEnergy F T v₀.1 t)) :=
      (hE_cont (v₀.1, t) ⟨v₀.2, ht_nn⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hw_tend.prodMk_nhds tendsto_const_nhds,
          Filter.Eventually.of_forall fun k ↦ ⟨hw_mem k, ht_nn⟩⟩)
    have hright : Tendsto (fun k ↦ radialEnergy F T (w k) (τ k)) atTop
        (𝓝 (radialEnergy F T v₀.1 t₀)) :=
      (hE_cont (v₀.1, t₀) ⟨v₀.2, ht₀_nn⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hw_tend.prodMk_nhds hτ_tend,
          Filter.Eventually.of_forall fun k ↦ ⟨hw_mem k, (radialMaxPoint_pos h1 (hw_mem k)).le⟩⟩)
    exact le_of_tendsto_of_tendsto hleft hright
      (Filter.Eventually.of_forall fun k ↦ isMaxOn_radialMaxPoint h1 (hw_mem k) ht)
  change Tendsto τ atTop (𝓝 (radialMaxPoint K F T r R v₀.1))
  rwa [← radialMaxPoint_unique h1 v₀.2 ht₀_ann ht₀_max]

/-- Vanishing of the radial potential $\mathcal{F}(T(u), u, u / \|u\|) = 0$ at every $u \in U_b$. -/
theorem potential_eq_zero_of_mem_nehariManifold {u : X} (hu : u ∈ nehariManifold K F T r R) :
    F (T u) u (‖u‖⁻¹ • u) = 0 := by
  obtain ⟨huK, hu0, _⟩ := (mem_nehariManifold_iff_norm hK h1).mp hu
  have hv : ‖u‖⁻¹ • u ∈ coneSphere K 1 := norm_inv_smul_mem_coneSphere hK huK hu0
  have hloc : IsLocalMax (radialEnergy F T (‖u‖⁻¹ • u)) ‖u‖ :=
    (isMaxOn_openAnnularInterval_of_mem_nehariManifold hK h1 hu).isLocalMax
      ((isOpen_openAnnularInterval r R).mem_nhds
        (norm_mem_openAnnularInterval_of_mem_nehariManifold h1 hu))
  have hderiv := hasDerivAt_radialEnergy hK hTK hT_cont hF_cont hv (norm_pos_iff.mpr hu0)
  rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hu0)] at hderiv
  exact hloc.hasDerivAt_eq_zero hderiv

private lemma continuous_radialMaxPoint_on_posNorm :
    Continuous (fun y : {x : K | 0 < ‖x.1‖} ↦
      radialMaxPoint K F T r R (‖y.1.1‖⁻¹ • y.1.1)) := by
  have hval : Continuous (fun y : {x : K | 0 < ‖x.1‖} ↦ y.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (continuousOn_radialMaxPoint hK hTK hT_cont hF_cont h1).comp_continuous
    ((hval.norm.inv₀ fun y ↦ y.2.ne').smul hval)
    fun y ↦ norm_inv_smul_mem_coneSphere hK y.1.2 (norm_pos_iff.mp y.2)

/-- Relative openness of the Nehari sublevel set $U$ in the cone $K$. -/
theorem isOpen_preimage_nehariSublevelSet :
    IsOpen ((↑) ⁻¹' nehariSublevelSet K F T r R : Set K) := by
  obtain ⟨r₀, _, hr₀, _, _, _, hmem⟩ := h1.exists_bounds
  let O_pos : Set K := {x : K | 0 < ‖x.1‖}
  have hO_pos : IsOpen O_pos := isOpen_lt continuous_const continuous_subtype_val.norm
  have hnorm_pos : Continuous (fun y : O_pos ↦ ‖y.1.1‖) :=
    (continuous_subtype_val.comp continuous_subtype_val).norm
  have hW_open : IsOpen (Subtype.val ''
      {y : O_pos | ‖y.1.1‖ < radialMaxPoint K F T r R (‖y.1.1‖⁻¹ • y.1.1)}) :=
    hO_pos.isOpenMap_subtype_val _
      (isOpen_lt hnorm_pos (continuous_radialMaxPoint_on_posNorm hK hTK hT_cont hF_cont h1))
  have heq : ((↑) ⁻¹' nehariSublevelSet K F T r R : Set K) =
      {x : K | ‖x.1‖ < r₀} ∪ Subtype.val ''
        {y : O_pos | ‖y.1.1‖ < radialMaxPoint K F T r R (‖y.1.1‖⁻¹ • y.1.1)} := by
    classical
    ext x
    simp only [mem_preimage, mem_nehariSublevelSet_iff_norm hK h1, x.2, true_and, mem_union,
      Set.mem_ofPred_eq, mem_image]
    refine ⟨?_, ?_⟩
    · rintro (h0 | hlt)
      · exact Or.inl (by simp [h0, hr₀])
      · exact if h0 : x.1 = 0 then Or.inl (by simp [h0, hr₀])
          else Or.inr ⟨⟨x, norm_pos_iff.mpr h0⟩, hlt, rfl⟩
    · rintro (hr₀_lt | ⟨_, hlt, rfl⟩)
      · exact if h0 : x.1 = 0 then Or.inl h0
          else Or.inr (hr₀_lt.trans (hmem _ (norm_inv_smul_mem_coneSphere hK x.2 h0)).1)
      · exact Or.inr hlt
  exact heq ▸ (isOpen_lt continuous_subtype_val.norm continuous_const).union hW_open

/-- Closedness of the closed Nehari sublevel set $D$ in $X$. -/
theorem isClosed_nehariClosedSublevelSet : IsClosed (nehariClosedSublevelSet K F T r R) := by
  let O_pos : Set K := {x : K | 0 < ‖x.1‖}
  have hO_pos : IsOpen O_pos := isOpen_lt continuous_const continuous_subtype_val.norm
  have hW_open : IsOpen (Subtype.val ''
      {y : O_pos | radialMaxPoint K F T r R (‖y.1.1‖⁻¹ • y.1.1) < ‖y.1.1‖}) :=
    hO_pos.isOpenMap_subtype_val _ (isOpen_lt
      (continuous_radialMaxPoint_on_posNorm hK hTK hT_cont hF_cont h1)
      (continuous_subtype_val.comp continuous_subtype_val).norm)
  have hpre_closed : IsClosed ((↑) ⁻¹' nehariClosedSublevelSet K F T r R : Set K) := by
    rw [← isOpen_compl_iff]
    have hcompl_eq : ((↑) ⁻¹' nehariClosedSublevelSet K F T r R : Set K)ᶜ =
        Subtype.val '' {y : O_pos | radialMaxPoint K F T r R (‖y.1.1‖⁻¹ • y.1.1) < ‖y.1.1‖} := by
      ext x
      simp only [mem_compl_iff, mem_preimage, mem_nehariClosedSublevelSet_iff_norm hK h1, x.2,
        true_and, not_or, not_le, mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hne, hgt⟩ ↦ ⟨⟨x, norm_pos_iff.mpr hne⟩, hgt, rfl⟩,
        fun ⟨y, hgt, hyx⟩ ↦ hyx ▸ ⟨norm_pos_iff.mp y.2, hgt⟩⟩
    exact hcompl_eq ▸ hW_open
  have himg_eq : Subtype.val '' ((↑) ⁻¹' nehariClosedSublevelSet K F T r R : Set K) =
      nehariClosedSublevelSet K F T r R := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr (nehariClosedSublevelSet_subset_cone hK)]
  exact himg_eq ▸ hK.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hpre_closed

/-- Closure identity $\overline{U} = D$ for the Nehari sublevel set. -/
theorem closure_nehariSublevelSet_eq :
    closure (nehariSublevelSet K F T r R) = nehariClosedSublevelSet K F T r R := by
  refine Subset.antisymm
    ((isClosed_nehariClosedSublevelSet hK hTK hT_cont hF_cont h1).closure_subset_iff.mpr
      fun u ⟨v, hv, t, ht_nn, ht_lt, hu⟩ ↦ ⟨v, hv, t, ht_nn, ht_lt.le, hu⟩) ?_
  rintro _ ⟨v, hv, t, ht_nn, ht_le, rfl⟩
  rcases eq_or_lt_of_le ht_nn with rfl | ht_pos
  · simpa using subset_closure (zero_mem_nehariSublevelSet hK h1)
  · have ht_cl : t ∈ closure (Set.Ioo 0 t) := by
      rw [closure_Ioo ht_pos.ne]; exact ⟨ht_pos.le, le_rfl⟩
    have himg : t • v ∈ closure ((· • v) '' Set.Ioo 0 t) :=
      image_closure_subset_closure_image (continuous_id.smul continuous_const)
        (mem_image_of_mem _ ht_cl)
    exact closure_mono
      (by rintro _ ⟨s, hs, rfl⟩; exact ⟨v, hv, s, hs.1.le, hs.2.trans_le ht_le, rfl⟩) himg

/-- Set-difference identity $\overline{U} \setminus U = U_b$ identifying the Nehari-type manifold
as the boundary $\overline{U} \setminus U$. -/
theorem closure_diff_nehariSublevelSet_eq :
    closure (nehariSublevelSet K F T r R) \ nehariSublevelSet K F T r R =
      nehariManifold K F T r R := by
  rw [closure_nehariSublevelSet_eq hK hTK hT_cont hF_cont h1]
  ext u
  rw [Set.mem_sdiff, mem_nehariClosedSublevelSet_iff_norm hK h1,
    mem_nehariSublevelSet_iff_norm hK h1, mem_nehariManifold_iff_norm hK h1]
  exact ⟨fun ⟨⟨huK, h⟩, hnot⟩ ↦ h.elim (fun h0 ↦ False.elim (hnot ⟨huK, Or.inl h0⟩)) fun hle ↦
      ⟨huK, fun h0 ↦ hnot ⟨huK, Or.inl h0⟩,
        le_antisymm hle (not_lt.mp fun hlt ↦ hnot ⟨huK, Or.inr hlt⟩)⟩,
    fun ⟨huK, hu0, heq⟩ ↦ ⟨⟨huK, Or.inr heq.le⟩,
      by rintro ⟨_, h0 | hlt⟩; exacts [hu0 h0, hlt.ne heq]⟩⟩

/-- Relative-frontier identity in the subspace topology of $K$: the topological frontier of
$U$ inside $K$ is the preimage of $U_b$. -/
theorem frontier_preimage_nehariSublevelSet_eq :
    frontier ((↑) ⁻¹' nehariSublevelSet K F T r R : Set K) =
      ((↑) ⁻¹' nehariManifold K F T r R : Set K) := by
  have hopen := isOpen_preimage_nehariSublevelSet hK hTK hT_cont hF_cont h1
  have himg_eq : Subtype.val '' ((↑) ⁻¹' nehariSublevelSet K F T r R : Set K) =
      nehariSublevelSet K F T r R := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr (nehariSublevelSet_subset_cone hK)]
  ext x
  rw [frontier, Set.mem_sdiff, hopen.interior_eq, closure_subtype, himg_eq, mem_preimage,
    ← Set.mem_sdiff, closure_diff_nehariSublevelSet_eq hK hTK hT_cont hF_cont h1, mem_preimage]

end NehariTopology

end NehariProperties

end Papers.arxiv_2512_05055

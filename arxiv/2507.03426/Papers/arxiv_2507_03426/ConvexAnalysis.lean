module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Puchert, Marcel Schmidt, "Nonlinear
   resistance forms", arXiv:2507.03426v1, https://arxiv.org/abs/2507.03426. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03426.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences

/-!
# Convex Modular Functionals on Locally Convex Spaces

Formalization of Section 2.1 of *Nonlinear resistance forms* by Simon Puchert and Marcel Schmidt
(`arXiv:2507.03426v1`), proved under standard Lean axioms (`subsection:convex functionals`, lines
274--700 of `25_nonlinear_resistance_forms_2.tex`).

Main auxiliary lemmas include `limsup_smul_le_of_isGroundedConvex`,
`setOf_le_one_eq_setOf_luxemburgFunctional_le_one`, and
`orliczFunctional_convexConjugate_apply`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_03426

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### 1. Symmetrization, Modular Cone, and Radial Left-Continuity (Remark 2.1) -/

/-- Effective domain of symmetrization $\varrho_s(x) = \frac{1}{2}(\varrho(x) + \varrho(-x))$. -/
theorem modularDomain_symmetrization {V : Type*} [Neg V] (ρ : V → ℝ≥0∞) :
    Convex.modularDomain (Convex.symmetrization ρ) =
      {x ∈ Convex.modularDomain ρ | -x ∈ Convex.modularDomain ρ} := by
  ext x; simp [Convex.symmetrization_apply, lt_top_iff_ne_top, ENNReal.mul_eq_top]

/-- A functional $\varrho : V \to [0,\infty]$ equals its symmetrization iff $\varrho$ is even. -/
theorem symmetrization_eq_self_iff {V : Type*} [InvolutiveNeg V] (ρ : V → ℝ≥0∞) :
    Convex.symmetrization ρ = ρ ↔ ∀ x, ρ (-x) = ρ x :=
  ⟨fun h x ↦ (congr_fun h (-x)).symm.trans
      ((Convex.symmetrization_neg ρ x).trans (congr_fun h x)),
    fun h ↦ funext (Convex.symmetrization_eq_self h)⟩

/-- For grounded convex $\varrho$, $M(\varrho) = \{\lambda x \mid \lambda \ge 0, x \in D\}$. -/
theorem modularCone_eq_smul_modularDomain {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ρ : V → ℝ≥0∞} (hρ : Convex.IsGroundedConvex ρ) :
    Convex.modularCone ρ =
      {y : V | ∃ c : ℝ, 0 ≤ c ∧ ∃ x ∈ Convex.modularDomain ρ, y = c • x} := by
  ext y; rw [hρ.mem_modularCone_iff]
  refine ⟨fun ⟨c, hc, hcy⟩ ↦ ⟨c⁻¹, inv_nonneg.mpr hc.le, c • y, hcy, by simp [hc.ne']⟩, ?_⟩
  rintro ⟨c, hc0, x, hx, rfl⟩; rcases eq_or_lt_of_le hc0 with rfl | hcpos
  · exact ⟨1, zero_lt_one, by simpa using hρ.zero_mem_modularDomain⟩
  · exact ⟨c⁻¹, inv_pos.mpr hcpos, by simpa [hcpos.ne'] using hx⟩

/-- The unit ball $\{x \in V \mid \varrho(x) \le 1\}$ is radially absorbing on $M(\varrho)$. -/
theorem exists_pos_smul_le_one_of_mem_modularCone {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ρ : V → ℝ≥0∞} (hρ : Convex.IsGroundedConvex ρ) {x : V} (hx : x ∈ Convex.modularCone ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → t ≤ c → ρ (t • x) ≤ 1 := by
  have hlt := (hρ.luxemburgFunctional_lt_top_iff x).mpr hx
  rw [Convex.luxemburgFunctional_apply, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨r, hr, rfl, hrx⟩, _⟩ := hlt
  exact ⟨r⁻¹, inv_pos.mpr hr, fun t ht0 htr ↦ (hρ.mono_smul x ht0 htr).trans hrx⟩

/-- Radial monotonicity yields $\limsup_{\lambda \to 1^-} \varrho(\lambda x) \le \varrho(x)$. -/
theorem limsup_smul_le_of_isGroundedConvex {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ρ : V → ℝ≥0∞} (hρ : Convex.IsGroundedConvex ρ) (x : V) :
    limsup (fun r : ℝ ↦ ρ (r • x)) (𝓝[<] 1) ≤ ρ x :=
  Filter.limsup_le_of_le ⟨0, fun _ _ ↦ bot_le⟩ <| Eventually.mono
    (Ioo_mem_nhdsLT zero_lt_one) fun _ hr ↦ by simpa using hρ.mono_smul x hr.1.le hr.2.le

/-- Left-continuity of grounded convex $\varrho$ is equivalent to left-lower semicontinuity. -/
theorem isLeftContinuous_iff_le_liminf {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ρ : V → ℝ≥0∞} (hρ : Convex.IsGroundedConvex ρ) :
    Convex.IsLeftContinuous ρ ↔ ∀ x : V, ρ x ≤ liminf (fun r : ℝ ↦ ρ (r • x)) (𝓝[<] 1) := by
  have : NeBot (𝓝[<] (1 : ℝ)) := nhdsLT_neBot 1; rw [Convex.isLeftContinuous_iff]
  exact ⟨fun h x ↦ (h x).liminf_eq.ge,
    fun h x ↦ tendsto_of_le_liminf_of_limsup_le (h x) (limsup_smul_le_of_isGroundedConvex hρ x)⟩

/-- Equality of unit sublevel sets $\{x \mid \varrho(x) \le 1\} = \{x \mid \|x\|_L \le 1\}$. -/
theorem setOf_le_one_eq_setOf_luxemburgFunctional_le_one {V : Type*} [AddCommGroup V]
    [Module ℝ V] {ρ : V → ℝ≥0∞} (hρ : Convex.IsGroundedConvex ρ)
    (hlc : Convex.IsLeftContinuous ρ) :
    {x : V | ρ x ≤ 1} = {x : V | Convex.luxemburgFunctional ρ x ≤ 1} :=
  Set.ext fun x ↦ hρ.le_one_iff_luxemburgFunctional_le_one hlc x

/-- Unit-ball identity for LSC grounded convex $\varrho$ on a topological module. -/
theorem setOf_le_one_eq_setOf_luxemburgFunctional_le_one_of_lsc {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [ContinuousSMul ℝ V] {ρ : V → ℝ≥0∞}
    (hρ : Convex.IsGroundedConvex ρ) (hlsc : LowerSemicontinuous ρ) :
    {x : V | ρ x ≤ 1} = {x : V | Convex.luxemburgFunctional ρ x ≤ 1} :=
  setOf_le_one_eq_setOf_luxemburgFunctional_le_one hρ
    (hρ.isLeftContinuous_of_lowerSemicontinuous hlsc)

/-! ### 2. Epigraph Closedness and Sequential Lower Semicontinuity -/

/-- LSC of $\varrho : V \to [0,\infty]$ is equivalent to closedness of its real epigraph. -/
theorem lowerSemicontinuous_iff_isClosed_epigraph {V : Type*} [TopologicalSpace V]
    (ρ : V → ℝ≥0∞) :
    LowerSemicontinuous ρ ↔ IsClosed {p : V × ℝ | 0 ≤ p.2 ∧ ρ p.1 ≤ ENNReal.ofReal p.2} := by
  refine ⟨fun hlsc ↦ ?_, fun hclosed ↦ ?_⟩
  · change IsClosed (((Prod.snd : V × ℝ → ℝ) ⁻¹' Ici 0) ∩
      {p : V × ℝ | ρ p.1 ≤ ENNReal.ofReal p.2})
    refine (isClosed_Ici.preimage continuous_snd).inter (isOpen_compl_iff.mp ?_)
    rw [isOpen_iff_forall_mem_open]; intro p hp
    obtain ⟨r, hr1, hr2⟩ :=
      exists_between (not_le.mp (by simpa using hp) : ENNReal.ofReal p.2 < ρ p.1)
    exact ⟨{q : V × ℝ | ENNReal.ofReal q.2 < r} ∩ {q : V × ℝ | r < ρ q.1},
      fun q ⟨hq1, hq2⟩ hqle ↦ not_lt_of_ge (by simpa using hqle) (hq1.trans hq2),
      (isOpen_Iio.preimage (ENNReal.continuous_ofReal.comp continuous_snd)).inter
        ((hlsc.isOpen_preimage r).preimage continuous_fst), ⟨hr1, hr2⟩⟩
  · rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
    rcases eq_or_ne y ⊤ with rfl | hy
    · simp
    · have heq : ρ ⁻¹' Iic y = (fun x : V ↦ (x, y.toReal)) ⁻¹'
          {p : V × ℝ | 0 ≤ p.2 ∧ ρ p.1 ≤ ENNReal.ofReal p.2} := by
        ext x; simp [ENNReal.ofReal_toReal hy, ENNReal.toReal_nonneg]
      exact heq ▸ hclosed.preimage (continuous_id.prodMk continuous_const)

/-- Net characterization of LSC: $u_i \to x$ implies $\varrho(x) \le \liminf \varrho(u_i)$. -/
theorem LowerSemicontinuous.le_liminf_of_tendsto {V ι : Type*} [TopologicalSpace V]
    {ρ : V → ℝ≥0∞} (hlsc : LowerSemicontinuous ρ) {l : Filter ι} {u : ι → V} {x : V}
    (hu : Tendsto u l (𝓝 x)) : ρ x ≤ liminf (fun i ↦ ρ (u i)) l := by
  rcases eq_or_neBot l with rfl | _
  · simp
  · exact (lowerSemicontinuous_iff_le_liminf.mp hlsc x).trans (Filter.liminf_le_liminf_of_le hu)

/-- Lower semicontinuity implies sequential lower semicontinuity. -/
theorem LowerSemicontinuous.seqLowerSemicontinuous {V : Type*} [TopologicalSpace V]
    {ρ : V → ℝ≥0∞} (hlsc : LowerSemicontinuous ρ) : SeqLowerSemicontinuous ρ :=
  (seqLowerSemicontinuous_iff ρ).mpr fun _ _ hu ↦
    Papers.arxiv_2507_03426.LowerSemicontinuous.le_liminf_of_tendsto hlsc hu

/-- On a sequential space, lower semicontinuity and sequential lower semicontinuity coincide. -/
theorem lowerSemicontinuous_iff_seqLowerSemicontinuous_of_sequentialSpace {V : Type*}
    [TopologicalSpace V] [SequentialSpace V] (ρ : V → ℝ≥0∞) :
    LowerSemicontinuous ρ ↔ SeqLowerSemicontinuous ρ := by
  refine ⟨LowerSemicontinuous.seqLowerSemicontinuous, fun hseq ↦ ?_⟩
  rw [seqLowerSemicontinuous_iff] at hseq; rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
  rw [← isSeqClosed_iff_isClosed]; intro u x humem hux
  refine (hseq u x hux).trans ?_; rw [Filter.liminf_eq]
  exact sSup_le fun _ (hb : ∀ᶠ n in atTop, _ ≤ ρ (u n)) ↦
    let ⟨n, hn⟩ := hb.exists; hn.trans (humem n)

/-- On a first-countable space, lower semicontinuity is equivalent to sequential LSC. -/
theorem lowerSemicontinuous_iff_seqLowerSemicontinuous {V : Type*}
    [TopologicalSpace V] [FirstCountableTopology V] (ρ : V → ℝ≥0∞) :
    LowerSemicontinuous ρ ↔ SeqLowerSemicontinuous ρ :=
  lowerSemicontinuous_iff_seqLowerSemicontinuous_of_sequentialSpace ρ

/-! ### 3. Canonical Continuous-Dual Pairing and Fenchel--Moreau Formulas -/

/-- Canonical evaluation pairing $(\varphi, x) = \varphi(x)$ on $V \to_L \mathbb{R}$. -/
def clmPairing (V : Type*) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] :
    (V →L[ℝ] ℝ) →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun φ := φ.toLinearMap; map_add' _ _ := rfl; map_smul' _ _ := rfl

theorem clmPairing_def (V : Type*) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] :
    clmPairing V = LinearMap.mk
      ⟨fun φ : V →L[ℝ] ℝ ↦ φ.toLinearMap, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl) := by rfl

@[simp, grind =]
theorem clmPairing_apply {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (φ : V →L[ℝ] ℝ) (x : V) : clmPairing V φ x = φ x := by rfl

/-- Every continuous linear functional on $V$ is represented by `clmPairing V`. -/
theorem clmPairing_surjective (V : Type*) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] :
    ∀ ℓ : V →L[ℝ] ℝ, ∃ φ : V →L[ℝ] ℝ, ∀ x : V, clmPairing V φ x = ℓ x := fun ℓ ↦ ⟨ℓ, fun _ ↦ rfl⟩

/-- On a Hausdorff locally convex space, the continuous dual separates points. -/
theorem clmPairing_separatesPoints {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {x y : V} (hxy : x ≠ y) : ∃ φ : V →L[ℝ] ℝ, clmPairing V φ x ≠ clmPairing V φ y := by
  obtain ⟨φ, _, hx, hy⟩ := geometric_hahn_banach_point_closed (convex_singleton y)
    isClosed_singleton (Set.mem_singleton_iff.not.mpr hxy)
  exact ⟨φ, ne_of_lt (hx.trans (hy y rfl))⟩

/-- The supremum defining $\varrho^*(\varphi)$ equals the supremum restricted to $D(\varrho)$. -/
theorem convexConjugate_eq_iSup_modularDomain {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ρ : V → ℝ≥0∞) (φ : V') :
    Convex.convexConjugate B ρ φ =
      ⨆ x ∈ Convex.modularDomain ρ, ENNReal.ofReal (B φ x) - ρ x := by
  rw [Convex.convexConjugate_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_)
    (iSup₂_le fun x _ ↦ le_iSup (fun y : V ↦ ENNReal.ofReal (B φ y) - ρ y) x)
  rcases eq_or_ne (ρ x) ⊤ with htop | hne; · simp [htop]
  · exact le_iSup₂ (f := fun y (_ : y ∈ Convex.modularDomain ρ) ↦ ENNReal.ofReal (B φ y) - ρ y)
      x ((Convex.mem_modularDomain_iff ρ x).mpr hne.lt_top)

/-- **Fenchel--Moreau biconjugation** on the canonical dual $V' = (V \to_L \mathbb{R})$. -/
theorem convexConjugate_convexConjugate_clmPairing {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {ρ : V → ℝ≥0∞} (hρ : Convex.IsGroundedConvex ρ) (hlsc : LowerSemicontinuous ρ) (x : V) :
    Convex.convexConjugate (clmPairing V).flip
        (Convex.convexConjugate (clmPairing V) ρ) x = ρ x :=
  hρ.convexConjugate_convexConjugate_apply (clmPairing_surjective V) hlsc x

/-- Dual Orlicz formula for $\varrho^*$. -/
theorem orliczFunctional_convexConjugate_apply {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] {B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB : ∀ ℓ : V →L[ℝ] ℝ, ∃ φ : V', ∀ x : V, B φ x = ℓ x) {ρ : V → ℝ≥0∞}
    (hρ : Convex.IsGroundedConvex ρ) (hlsc : LowerSemicontinuous ρ) (φ : V') :
    Convex.orliczFunctional B.flip (Convex.convexConjugate B ρ) φ =
      ⨆ x ∈ {x : V | ρ x ≤ 1}, ENNReal.ofReal (B φ x) := by
  rw [Convex.orliczFunctional_apply, hρ.convexConjugate_convexConjugate_eq hB hlsc]; rfl

/-- Dual Orlicz formula on the canonical continuous dual $V' = (V \to_L \mathbb{R})$. -/
theorem orliczFunctional_clmPairing_convexConjugate_apply {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [LocallyConvexSpace ℝ V] {ρ : V → ℝ≥0∞} (hρ : Convex.IsGroundedConvex ρ)
    (hlsc : LowerSemicontinuous ρ) (φ : V →L[ℝ] ℝ) :
    Convex.orliczFunctional (clmPairing V).flip (Convex.convexConjugate (clmPairing V) ρ) φ =
      ⨆ x ∈ {x : V | ρ x ≤ 1}, ENNReal.ofReal (φ x) :=
  orliczFunctional_convexConjugate_apply (clmPairing_surjective V) hρ hlsc φ

/-! ### 4. Example 2.2: Real Power-Modular Duality -/

/-- The scalar power modular $f_p(t) = p^{-1} |t|^p$ on $\mathbb{R}$ valued in $[0, \infty]$. -/
def realPowerModular (p : ℝ) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (|t| ^ p / p)

theorem realPowerModular_def (p : ℝ) :
    realPowerModular p = fun t : ℝ ↦ ENNReal.ofReal (|t| ^ p / p) := by rfl

@[simp, grind =]
theorem realPowerModular_apply (p : ℝ) (t : ℝ) :
    realPowerModular p t = ENNReal.ofReal (|t| ^ p / p) := by rfl

/-- Evenness of `realPowerModular p`. -/
theorem realPowerModular_neg (p : ℝ) (t : ℝ) :
    realPowerModular p (-t) = realPowerModular p t := by simp

/-- Positive $p$-homogeneity of `realPowerModular p`. -/
theorem isPosHomogeneous_realPowerModular (p : ℝ) :
    Convex.IsPosHomogeneous p (realPowerModular p) := by
  rw [Convex.isPosHomogeneous_iff]; intro t c hc
  simp only [realPowerModular_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
    Real.mul_rpow hc (abs_nonneg t), mul_div_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hc p)]

private lemma holderConj_mul_sub_one {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : q⁻¹ + p⁻¹ = 1) :
    (q - 1) * p = q := by field_simp [hp.ne', hq.ne'] at hpq; linarith

private lemma sign_mul_self (s : ℝ) : s * (if 0 ≤ s then (1 : ℝ) else -1) = |s| := by
  split_ifs with hs
  · rw [mul_one, abs_of_nonneg hs]
  · rw [mul_neg_one, abs_of_neg (not_le.mp hs)]

private lemma abs_sign (s : ℝ) : |if 0 ≤ s then (1 : ℝ) else -1| = 1 := by split_ifs <;> simp

/-- Conjugate of $f_p(t) = p^{-1} |t|^p$ for $1 < p < \infty$ and $q^{-1} + p^{-1} = 1$. -/
theorem convexConjugate_realPowerModular_of_one_lt {p q : ℝ} (hp : 1 < p)
    (hpq : q⁻¹ + p⁻¹ = 1) (s : ℝ) :
    Convex.convexConjugate (LinearMap.mul ℝ ℝ) (realPowerModular p) s = realPowerModular q s := by
  have hconj : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, by linarith⟩
  have hp0 : 0 < p := zero_lt_one.trans hp; have hq0 : 0 < q := zero_lt_one.trans hconj.symm.lt
  rw [Convex.convexConjugate_apply, realPowerModular_apply]
  refine le_antisymm (iSup_le fun t ↦ ?_) ?_
  · rw [realPowerModular_apply, tsub_le_iff_right,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simp; linarith [Real.young_inequality t s hconj])
  · set t₀ := (if 0 ≤ s then 1 else -1) * |s| ^ (q - 1)
    have hst : s * t₀ = |s| ^ q := by
      rw [← mul_assoc, sign_mul_self]; rcases eq_or_ne s 0 with rfl | _
      · simp [Real.zero_rpow hq0.ne']
      · rw [← Real.rpow_one_add' (abs_nonneg s) (by linarith), add_sub_cancel]
    have habst : |t₀| ^ p = |s| ^ q := by
      rw [abs_mul, abs_sign, one_mul, abs_of_nonneg (by positivity),
        ← Real.rpow_mul (abs_nonneg s), holderConj_mul_sub_one hp0 hq0 hpq]
    refine le_trans ?_ (le_iSup (fun t : ℝ ↦
      ENNReal.ofReal (LinearMap.mul ℝ ℝ s t) - realPowerModular p t) t₀)
    simp only [LinearMap.mul_apply', realPowerModular_apply, hst, habst]
    rw [← ENNReal.ofReal_sub _ (div_nonneg (by positivity) hp0.le)]
    exact le_of_eq (congrArg ENNReal.ofReal (by
      rw [show |s| ^ q - |s| ^ q / p = |s| ^ q * (1 - p⁻¹) by ring,
        show (1 : ℝ) - p⁻¹ = q⁻¹ by linarith, div_eq_mul_inv]))

/-- Conjugate of $f_1(t) = |t|$: $(f_1)^*(s) = 0$ if $|s| \le 1$ and $\infty$ if $|s| > 1$. -/
theorem convexConjugate_realPowerModular_one (s : ℝ) :
    Convex.convexConjugate (LinearMap.mul ℝ ℝ) (realPowerModular 1) s =
      if |s| ≤ 1 then 0 else ⊤ := by
  rw [Convex.convexConjugate_apply]
  simp only [LinearMap.mul_apply', realPowerModular_apply, Real.rpow_one, div_one]
  split_ifs with hs
  · refine le_antisymm (iSup_le fun t ↦ tsub_le_iff_right.mpr ?_) bot_le; rw [zero_add]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ((abs_mul s t).trans_le
      ((mul_le_mul_of_nonneg_right hs (abs_nonneg t)).trans_eq (one_mul _))))
  · push Not at hs; refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    set c := |s| - 1; have hc : 0 < c := sub_pos.mpr hs
    set M := ((r : ℝ) + 1) / c; have hM : 0 < M := by positivity
    refine le_trans ?_ (le_iSup (fun t : ℝ ↦ ENNReal.ofReal (s * t) - ENNReal.ofReal |t|)
      ((if 0 ≤ s then 1 else -1) * M))
    rw [show s * ((if 0 ≤ s then 1 else -1) * M) = |s| * M by rw [← mul_assoc, sign_mul_self],
      show |(if 0 ≤ s then 1 else -1) * M| = M by rw [abs_mul, abs_sign, one_mul, abs_of_pos hM],
      ← ENNReal.ofReal_sub _ hM.le, show |s| * M - M = c * M by simp only [c]; ring,
      mul_div_cancel₀ _ hc.ne', ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### 5. Proposition 2.4 and Corollary 2.5: Fundamental Inequalities and Dual Spaces -/

section FundamentalInequalitiesAndDuals

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']

/-- Fundamental Orlicz--Luxemburg sandwich and modular-cone characterization under LSC. -/
theorem luxemburgFunctional_le_orliczFunctional_and_le_two_mul [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : ∀ ℓ : V →L[ℝ] ℝ, ∃ φ : V', ∀ x : V, B φ x = ℓ x)
    {ρ : V → ℝ≥0∞} (hρ : Convex.IsGroundedConvex ρ) (hlsc : LowerSemicontinuous ρ) (x : V) :
    (Convex.orliczFunctional B ρ x < ⊤ ↔ x ∈ Convex.modularCone ρ) ∧
      Convex.luxemburgFunctional ρ x ≤ Convex.orliczFunctional B ρ x ∧
      Convex.orliczFunctional B ρ x ≤ 2 * Convex.luxemburgFunctional ρ x :=
  ⟨hρ.mem_modularCone_iff_orliczFunctional_lt_top hB hlsc x,
    hρ.luxemburgFunctional_le_orliczFunctional hB hlsc x,
    Convex.orliczFunctional_le_two_mul_luxemburgFunctional B ρ x⟩

/-- Orlicz--Luxemburg bound $\|x\|_O \le 2 \|x\|_L$ on the canonical continuous dual. -/
theorem orliczFunctional_clmPairing_le_two_mul_luxemburgFunctional [TopologicalSpace V]
    (ρ : V → ℝ≥0∞) (x : V) :
    Convex.orliczFunctional (clmPairing V) ρ x ≤ 2 * Convex.luxemburgFunctional ρ x :=
  Convex.orliczFunctional_le_two_mul_luxemburgFunctional (clmPairing V) ρ x

/-- Finiteness of the continuous-dual Orlicz functional on $M(\varrho)$. -/
theorem orliczFunctional_clmPairing_lt_top_of_mem_modularCone [TopologicalSpace V]
    {ρ : V → ℝ≥0∞} (hρ : Convex.IsGroundedConvex ρ) {x : V} (hx : x ∈ Convex.modularCone ρ) :
    Convex.orliczFunctional (clmPairing V) ρ x < ⊤ :=
  hρ.orliczFunctional_lt_top_of_mem_modularCone (clmPairing V) hx

/-- Generalized Hölder bound $\varphi(x) \le \|\varphi\|_{L,\varrho^*} \|x\|_{O,\varrho}$. -/
theorem pairing_clmPairing_le_luxemburgFunctional_mul_orliczFunctional [TopologicalSpace V]
    {ρ : V → ℝ≥0∞} (hρ : Convex.IsGroundedConvex ρ) {φ : V →L[ℝ] ℝ}
    (hφ : φ ∈ Convex.modularCone (Convex.convexConjugate (clmPairing V) ρ)) {x : V}
    (hx : Convex.orliczFunctional (clmPairing V) ρ x < ⊤) :
    ENNReal.ofReal (φ x) ≤ Convex.luxemburgFunctional
      (Convex.convexConjugate (clmPairing V) ρ) φ * Convex.orliczFunctional (clmPairing V) ρ x :=
  hρ.pairing_le_luxemburgFunctional_mul_orliczFunctional (clmPairing V) hφ hx

/-- Fundamental sandwich $\|x\|_L \le \|x\|_O \le 2 \|x\|_L$ on the canonical dual under LSC. -/
theorem luxemburgFunctional_le_orliczFunctional_clmPairing [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {ρ : V → ℝ≥0∞} (hρ : Convex.IsGroundedConvex ρ) (hlsc : LowerSemicontinuous ρ) (x : V) :
    (Convex.orliczFunctional (clmPairing V) ρ x < ⊤ ↔ x ∈ Convex.modularCone ρ) ∧
      Convex.luxemburgFunctional ρ x ≤ Convex.orliczFunctional (clmPairing V) ρ x ∧
      Convex.orliczFunctional (clmPairing V) ρ x ≤ 2 * Convex.luxemburgFunctional ρ x :=
  luxemburgFunctional_le_orliczFunctional_and_le_two_mul (clmPairing_surjective V) hρ hlsc x

/-- Dual pairing bound $\varphi(x) \le \|\varphi\|_{O,\varrho^*} \|x\|_{L,\varrho}$ under LSC. -/
theorem pairing_clmPairing_le_orliczFunctional_mul_luxemburgFunctional [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {ρ : V → ℝ≥0∞} (hρ : Convex.IsGroundedConvex ρ) (hlsc : LowerSemicontinuous ρ)
    {φ : V →L[ℝ] ℝ} (hφ : Convex.orliczFunctional (clmPairing V).flip
      (Convex.convexConjugate (clmPairing V) ρ) φ < ⊤) {x : V} (hx : x ∈ Convex.modularCone ρ) :
    ENNReal.ofReal (φ x) ≤ Convex.orliczFunctional (clmPairing V).flip
      (Convex.convexConjugate (clmPairing V) ρ) φ * Convex.luxemburgFunctional ρ x :=
  hρ.pairing_le_orliczFunctional_mul_luxemburgFunctional (clmPairing_surjective V) hlsc hφ hx

/-- Operator-norm duality $\|\varphi\|_{L'} = \|\varphi\|_{O, \varrho^*}$ and
$\|\varphi\|_{O'} = \|\varphi\|_{L, \varrho^*}$. -/
theorem orliczFunctional_dual_eq_opNorm_of_mem_modularCone [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : ∀ ℓ : V →L[ℝ] ℝ, ∃ φ : V', ∀ x : V, B φ x = ℓ x)
    {ρ : V → ℝ≥0∞} (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (hlsc : LowerSemicontinuous ρ) (φ : V')
    (hφ : φ ∈ Convex.modularCone (Convex.convexConjugate B ρ)) :
    ENNReal.ofReal ‖hρ.toLuxemburgCLM hB hsym hlsc φ
        ((hρ.convexConjugate_isGroundedConvex B).orliczFunctional_lt_top_of_mem_modularCone
          B.flip hφ)‖ = Convex.orliczFunctional B.flip (Convex.convexConjugate B ρ) φ ∧
    ENNReal.ofReal ‖hρ.toOrliczCLM B hsym φ hφ‖ =
      Convex.luxemburgFunctional (Convex.convexConjugate B ρ) φ :=
  ⟨hρ.orliczFunctional_dual_eq_opNorm hB hsym hlsc φ _,
    hρ.luxemburgFunctional_dual_eq_opNorm B hsym φ hφ⟩

/-- Duality of Luxemburg and Orlicz operator norms on $V' = (V \to_L \mathbb{R})$. -/
theorem luxemburgFunctional_dual_eq_opNorm_clmPairing [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {ρ : V → ℝ≥0∞} (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (hlsc : LowerSemicontinuous ρ) (φ : V →L[ℝ] ℝ)
    (hφ : φ ∈ Convex.modularCone (Convex.convexConjugate (clmPairing V) ρ)) :
    ENNReal.ofReal ‖hρ.toLuxemburgCLM (clmPairing_surjective V) hsym hlsc φ
        ((hρ.convexConjugate_isGroundedConvex (clmPairing V)
          |>.orliczFunctional_lt_top_of_mem_modularCone (clmPairing V).flip hφ))‖ =
      Convex.orliczFunctional (clmPairing V).flip (Convex.convexConjugate (clmPairing V) ρ) φ ∧
    ENNReal.ofReal ‖hρ.toOrliczCLM (clmPairing V) hsym φ hφ‖ =
      Convex.luxemburgFunctional (Convex.convexConjugate (clmPairing V) ρ) φ :=
  orliczFunctional_dual_eq_opNorm_of_mem_modularCone (clmPairing_surjective V) hρ hsym hlsc φ hφ

end FundamentalInequalitiesAndDuals

/-! ### 6. $\Delta_2$ and $\nabla_2$ Conditions, Remark 2.6, and Lemma 2.7 -/

/-- Under the $\Delta_2$-condition, the effective domain $D(\varrho)$ equals $M(\varrho)$. -/
theorem modularDomain_eq_modularCone_of_hasDelta2 {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ρ : V → ℝ≥0∞} (hρ : Convex.IsGroundedConvex ρ) (hΔ : Convex.HasDelta2 ρ) :
    Convex.modularDomain ρ = Convex.modularCone ρ := by
  refine Subset.antisymm hρ.modularDomain_subset_modularCone fun y hy ↦ ?_
  obtain ⟨C, _, hC⟩ := (Convex.hasDelta2_iff ρ).mp hΔ
  have hpow (n : ℕ) {x : V} (hx : x ∈ Convex.modularDomain ρ) :
      ((2 : ℝ) ^ n) • x ∈ Convex.modularDomain ρ := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Convex.mem_modularDomain_iff, pow_succ', mul_smul]
      exact (hC _ ih).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((Convex.mem_modularDomain_iff ρ _).mp ih))
  obtain ⟨c, hc, hcy⟩ := (hρ.mem_modularCone_iff y).mp hy
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (1 / 2 : ℝ) < 1)
  have h1le : 1 ≤ (2 : ℝ) ^ n * c := by
    rw [one_div, inv_pow] at hn; exact ((inv_lt_iff_one_lt_mul₀' (by positivity)).mp hn).le
  have hmono := hρ.mono_smul (((2 : ℝ) ^ n * c) • y) (by positivity) (inv_le_one_of_one_le₀ h1le)
  rw [inv_smul_smul₀ (by positivity), one_smul] at hmono
  exact (Convex.mem_modularDomain_iff ρ y).mpr (hmono.trans_lt
    ((Convex.mem_modularDomain_iff ρ _).mp (mul_smul ((2 : ℝ) ^ n) c y ▸ hpow n hcy)))

/-- Any $\Delta_2$-constant $C$ for grounded convex $\varrho \not\equiv 0$ satisfies $C \ge 2$. -/
theorem two_le_of_delta2_bound {V : Type*} [AddCommGroup V] [Module ℝ V] {ρ : V → ℝ≥0∞}
    (hρ : Convex.IsGroundedConvex ρ) (hx : ∃ x ∈ Convex.modularDomain ρ, ρ x ≠ 0)
    {C : ℝ} (hC : ∀ x ∈ Convex.modularDomain ρ, ρ ((2 : ℝ) • x) ≤ ENNReal.ofReal C * ρ x) :
    2 ≤ C := by
  obtain ⟨x, hxdom, hx0⟩ := hx
  have h2le : ENNReal.ofReal 2 ≤ ENNReal.ofReal C :=
    (ENNReal.mul_le_mul_iff_left hx0 ((Convex.mem_modularDomain_iff ρ x).mp hxdom).ne).mp
      ((hρ.le_smul_of_one_le x (by norm_num : (1 : ℝ) ≤ 2)).trans (hC x hxdom))
  by_contra! hlt; rcases le_or_gt C 0 with hC0 | hC0
  · rw [ENNReal.ofReal_of_nonpos hC0] at h2le; norm_num at h2le
  · exact not_le_of_gt hlt ((ENNReal.ofReal_le_ofReal_iff hC0.le).mp h2le)

/-- For grounded convex $\varrho$ and $K \le 2$, $K \varrho(x) \le \varrho(2x)$ automatically. -/
theorem ofReal_mul_le_smul_two {V : Type*} [AddCommGroup V] [Module ℝ V] {ρ : V → ℝ≥0∞}
    (hρ : Convex.IsGroundedConvex ρ) {K : ℝ} (hK : K ≤ 2) (x : V) :
    ENNReal.ofReal K * ρ x ≤ ρ ((2 : ℝ) • x) :=
  (mul_le_mul_left (ENNReal.ofReal_le_ofReal hK) (ρ x)).trans (hρ.le_smul_of_one_le x one_le_two)

private lemma mul_tsub_ofReal (c : ℝ) (a b : ℝ≥0∞) :
    ENNReal.ofReal c * (a - b) = ENNReal.ofReal c * a - ENNReal.ofReal c * b :=
  ENNReal.mul_sub (a := ENNReal.ofReal c) (b := a) (c := b) fun _ _ ↦ ENNReal.ofReal_ne_top

private lemma convexConjugate_scale_le {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) {ρ : V → ℝ≥0∞} {c : ℝ}
    (hc : 0 ≤ c) (hρ : ∀ x : V, ρ ((2 : ℝ) • x) ≤ ENNReal.ofReal c * ρ x) (ψ : V') :
    ENNReal.ofReal c * Convex.convexConjugate B ρ ψ ≤
      Convex.convexConjugate B ρ ((c / 2) • ψ) := by
  rw [Convex.convexConjugate_apply, ENNReal.mul_iSup]; refine iSup_le fun x ↦ ?_
  rw [mul_tsub_ofReal c, ← ENNReal.ofReal_mul hc,
    show c * B ψ x = B ((c / 2) • ψ) ((2 : ℝ) • x) by simp [smul_eq_mul]; ring]
  refine (tsub_le_tsub_left (hρ x) _).trans ?_; rw [Convex.convexConjugate_apply]
  exact le_iSup (fun y : V ↦ ENNReal.ofReal (B ((c / 2) • ψ) y) - ρ y) ((2 : ℝ) • x)

private lemma scale_convexConjugate_le {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) {ρ : V → ℝ≥0∞} {c : ℝ}
    (hc : 0 ≤ c) (hρ : ∀ x : V, ENNReal.ofReal c * ρ x ≤ ρ ((2 : ℝ) • x)) (ψ : V') :
    Convex.convexConjugate B ρ ((c / 2) • ψ) ≤
      ENNReal.ofReal c * Convex.convexConjugate B ρ ψ := by
  rw [Convex.convexConjugate_apply]; refine iSup_le fun y ↦ ?_
  set x := (1 / 2 : ℝ) • y; have hy : y = (2 : ℝ) • x := by simp [x, smul_smul]
  rw [show B ((c / 2) • ψ) y = c * B ψ x by rw [hy]; simp [smul_eq_mul]; ring,
    ENNReal.ofReal_mul hc, hy]
  refine (tsub_le_tsub_left (hρ x) _).trans ?_
  rw [← mul_tsub_ofReal c, Convex.convexConjugate_apply]
  exact mul_le_mul_right (le_iSup (fun z : V ↦ ENNReal.ofReal (B ψ z) - ρ z) x) _

/-- **Duality (a)**: $\varrho \in \Delta_2 \implies \varrho^* \in \nabla_2$. -/
theorem hasNabla2_convexConjugate_of_hasDelta2 {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) {ρ : V → ℝ≥0∞}
    (hρ : Convex.IsGroundedConvex ρ) (hΔ : Convex.HasDelta2 ρ) :
    Convex.HasNabla2 (Convex.convexConjugate B ρ) := by
  obtain ⟨C₀, _, hC₀⟩ := (Convex.hasDelta2_iff ρ).mp hΔ
  set C := max C₀ 3; have hC3 : 3 ≤ C := le_max_right C₀ 3; have hC0 : 0 < C := by linarith
  have hC_all (x : V) : ρ ((2 : ℝ) • x) ≤ ENNReal.ofReal C * ρ x := by
    rcases eq_or_ne (ρ x) ⊤ with htop | hne
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC0).ne']; exact le_top
    · exact (hC₀ x ((Convex.mem_modularDomain_iff ρ x).mpr hne.lt_top)).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left C₀ 3)) _)
  set K := (2 * C - 3) / (C - 2); rw [Convex.hasNabla2_iff]
  refine ⟨K, (lt_div_iff₀ (by linarith)).mpr (by linarith), fun φ hφ ↦ ?_⟩
  have hφlt : Convex.convexConjugate B ρ φ < ⊤ := (Convex.mem_modularDomain_iff _ φ).mp hφ
  have hscaleφ : ENNReal.ofReal C * Convex.convexConjugate B ρ ((2 / C) • φ) ≤
      Convex.convexConjugate B ρ φ :=
    (convexConjugate_scale_le B hC0.le hC_all ((2 / C) • φ)).trans_eq <| by
      rw [smul_smul, show C / 2 * (2 / C) = 1 by field_simp [hC0.ne'], one_smul]
  set lam := C / (2 * C - 2)
  have hconv := (hρ.convexConjugate_isGroundedConvex B).convex_combo (x := (2 / C) • φ)
    (y := (2 : ℝ) • φ) (div_nonneg hC0.le (by linarith))
    (sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))) (add_sub_cancel lam 1)
  rw [smul_smul, smul_smul, ← add_smul, show lam * (2 / C) + (1 - lam) * 2 = 1 by
    simp only [lam]; field_simp [hC0.ne', (by linarith : C - 1 ≠ 0)]; ring, one_smul] at hconv
  have hscaled : ENNReal.ofReal (2 * C - 2) * Convex.convexConjugate B ρ φ ≤
      ENNReal.ofReal (2 * C - 2) * (ENNReal.ofReal lam * Convex.convexConjugate B ρ ((2 / C) • φ)
        + ENNReal.ofReal (1 - lam) * Convex.convexConjugate B ρ ((2 : ℝ) • φ)) := by gcongr
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul (by linarith), mul_div_cancel₀ _ (by linarith : 2 * C - 2 ≠ 0),
    show (2 * C - 2) * (1 - lam) = C - 2 by
      simp only [lam]; field_simp [(by linarith : C - 1 ≠ 0)]; ring,
    show 2 * C - 2 = 1 + (2 * C - 3) by ring, ENNReal.ofReal_add zero_le_one (by linarith),
    ENNReal.ofReal_one, add_mul, one_mul] at hscaled
  have hle3 :=
    (ENNReal.add_le_add_iff_left hφlt.ne).mp (hscaled.trans (add_le_add_left hscaleφ _))
  have h1 : ENNReal.ofReal (C - 2)⁻¹ * (ENNReal.ofReal (2 * C - 3) *
      Convex.convexConjugate B ρ φ) ≤ ENNReal.ofReal (C - 2)⁻¹ *
      (ENNReal.ofReal (C - 2) * Convex.convexConjugate B ρ ((2 : ℝ) • φ)) := by gcongr
  rwa [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith)),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith)),
    inv_mul_cancel₀ (by linarith : C - 2 ≠ 0), ENNReal.ofReal_one, one_mul,
    show (C - 2)⁻¹ * (2 * C - 3) = K by simp [K]; ring] at h1

/-- **Duality (b)**: $\varrho \in \nabla_2 \implies \varrho^* \in \Delta_2$. -/
theorem hasDelta2_convexConjugate_of_hasNabla2 {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) {ρ : V → ℝ≥0∞}
    (hρ : Convex.IsGroundedConvex ρ) (hNabla : Convex.HasNabla2 ρ) :
    Convex.HasDelta2 (Convex.convexConjugate B ρ) := by
  obtain ⟨K, hK2, hK⟩ := (Convex.hasNabla2_iff ρ).mp hNabla
  have hK0 : 0 < K := zero_lt_two.trans hK2
  have hK_all (x : V) : ENNReal.ofReal K * ρ x ≤ ρ ((2 : ℝ) • x) := by
    rcases eq_or_ne (ρ x) ⊤ with htop | hne
    · have hmono : ρ x ≤ ρ ((2 : ℝ) • x) := by simpa using hρ.mono_smul x zero_le_one one_le_two
      rw [htop] at hmono; rw [top_le_iff.mp hmono]; exact le_top
    · exact hK x ((Convex.mem_modularDomain_iff ρ x).mpr hne.lt_top)
  have hiter (n : ℕ) (ψ : V') : Convex.convexConjugate B ρ (((K / 2) ^ n) • ψ) ≤
      ENNReal.ofReal (K ^ n) * Convex.convexConjugate B ρ ψ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul]; refine (scale_convexConjugate_le B hK0.le hK_all _).trans ?_
      rw [pow_succ', ENNReal.ofReal_mul hK0.le, mul_assoc]; gcongr
  obtain ⟨n, hn⟩ :=
    exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) ((div_lt_one hK0).mpr hK2)
  have h2le : 2 ≤ (K / 2) ^ n := ((inv_lt_inv₀ (by positivity) zero_lt_two).mp
    (by simpa [div_pow, inv_div, one_div] using hn)).le
  rw [Convex.hasDelta2_iff]; exact ⟨K ^ n, by positivity, fun φ _ ↦
    ((hρ.convexConjugate_isGroundedConvex B).mono_smul φ zero_le_two h2le).trans (hiter n φ)⟩

/-- **Duality (c, 1)**: $\varrho \in \Delta_2 \iff \varrho^* \in \nabla_2$. -/
theorem hasDelta2_iff_hasNabla2_convexConjugate {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] {B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB : ∀ ℓ : V →L[ℝ] ℝ, ∃ φ : V', ∀ x : V, B φ x = ℓ x) {ρ : V → ℝ≥0∞}
    (hρ : Convex.IsGroundedConvex ρ) (hlsc : LowerSemicontinuous ρ) :
    Convex.HasDelta2 ρ ↔ Convex.HasNabla2 (Convex.convexConjugate B ρ) :=
  ⟨hasNabla2_convexConjugate_of_hasDelta2 B hρ, fun hNabla ↦ by
    have hΔ := hasDelta2_convexConjugate_of_hasNabla2 B.flip
      (hρ.convexConjugate_isGroundedConvex B) hNabla
    rwa [hρ.convexConjugate_convexConjugate_eq hB hlsc] at hΔ⟩

/-- **Duality (c, 2)**: $\varrho \in \nabla_2 \iff \varrho^* \in \Delta_2$. -/
theorem hasNabla2_iff_hasDelta2_convexConjugate {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] {B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB : ∀ ℓ : V →L[ℝ] ℝ, ∃ φ : V', ∀ x : V, B φ x = ℓ x) {ρ : V → ℝ≥0∞}
    (hρ : Convex.IsGroundedConvex ρ) (hlsc : LowerSemicontinuous ρ) :
    Convex.HasNabla2 ρ ↔ Convex.HasDelta2 (Convex.convexConjugate B ρ) :=
  ⟨hasDelta2_convexConjugate_of_hasNabla2 B hρ, fun hΔ ↦ by
    have hNabla := hasNabla2_convexConjugate_of_hasDelta2 B.flip
      (hρ.convexConjugate_isGroundedConvex B) hΔ
    rwa [hρ.convexConjugate_convexConjugate_eq hB hlsc] at hNabla⟩

/-! ### 7. Proposition 2.8: Positively Homogeneous Modular Functionals -/

/-- Every positively $p$-homogeneous functional satisfies the $\Delta_2$-condition. -/
theorem hasDelta2_of_isPosHomogeneous {V : Type*} [SMul ℝ V] {p : ℝ} {ρ : V → ℝ≥0∞}
    (hhom : Convex.IsPosHomogeneous p ρ) : Convex.HasDelta2 ρ :=
  (Convex.hasDelta2_iff ρ).mpr
    ⟨(2 : ℝ) ^ p, Real.rpow_nonneg zero_le_two p, fun x _ ↦ (hhom.smul x zero_le_two).le⟩

/-- Positively $p$-homogeneous functionals with $p > 1$ satisfy the $\nabla_2$-condition. -/
theorem hasNabla2_of_isPosHomogeneous {V : Type*} [SMul ℝ V] {p : ℝ} {ρ : V → ℝ≥0∞}
    (hp : 1 < p) (hhom : Convex.IsPosHomogeneous p ρ) : Convex.HasNabla2 ρ :=
  (Convex.hasNabla2_iff ρ).mpr ⟨(2 : ℝ) ^ p, (Real.rpow_one 2).symm.trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp), fun x _ ↦ (hhom.smul x zero_le_two).ge⟩

/-- For positively $p$-homogeneous grounded convex $\varrho$, $M(\varrho) = D(\varrho)$. -/
theorem modularCone_eq_modularDomain_of_isPosHomogeneous {V : Type*} [AddCommGroup V]
    [Module ℝ V] {p : ℝ} {ρ : V → ℝ≥0∞} (hρ : Convex.IsGroundedConvex ρ)
    (hhom : Convex.IsPosHomogeneous p ρ) : Convex.modularCone ρ = Convex.modularDomain ρ :=
  (modularDomain_eq_modularCone_of_hasDelta2 hρ (hasDelta2_of_isPosHomogeneous hhom)).symm

/-- For positively $p$-homogeneous $\varrho$ ($p > 0$), $\|x\|_L = \varrho(x)^{1/p}$. -/
theorem luxemburgFunctional_eq_rpow {V : Type*} [SMul ℝ V] {p : ℝ} {ρ : V → ℝ≥0∞}
    (hp : 0 < p) (hhom : Convex.IsPosHomogeneous p ρ) (x : V) :
    Convex.luxemburgFunctional ρ x = ρ x ^ (1 / p) := by
  have h1p : 0 < 1 / p := one_div_pos.mpr hp
  rcases eq_or_ne (ρ x) 0 with h0 | hne0
  · rw [h0, ENNReal.zero_rpow_of_pos h1p]
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_) bot_le
    rcases eq_or_ne r ⊤ with rfl | hrne; · exact le_top
    · exact (Convex.luxemburgFunctional_le_ofReal (ENNReal.toReal_pos hr.ne' hrne) (by
        rw [hhom.smul x (by positivity), h0, mul_zero]; exact zero_le_one)).trans_eq
        (ENNReal.ofReal_toReal hrne)
  · rcases eq_or_ne (ρ x) ⊤ with htop | hfin
    · rw [htop, ENNReal.top_rpow_of_pos h1p, Convex.luxemburgFunctional_apply,
        show {r : ℝ≥0∞ | ∃ c : ℝ, 0 < c ∧ r = ENNReal.ofReal c ∧ ρ (c⁻¹ • x) ≤ 1} = ∅ from
          Set.eq_empty_of_forall_notMem fun r ⟨c, hc, _, hle⟩ ↦ absurd (top_le_iff.mp <| by
            rwa [hhom.smul x (by positivity), htop,
              ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hle)
            ENNReal.one_ne_top, sInf_empty]
    · set u := (ρ x).toReal; have hu0 : 0 < u := ENNReal.toReal_pos hne0 hfin
      have hueq : ρ x = ENNReal.ofReal u := (ENNReal.ofReal_toReal hfin).symm
      set c₀ := u ^ (1 / p); have hc₀ : 0 < c₀ := by positivity
      rw [hueq, ENNReal.ofReal_rpow_of_pos hu0]; refine le_antisymm
        (Convex.luxemburgFunctional_le_ofReal hc₀ (by
          rw [hhom.smul x (by positivity), hueq, ← ENNReal.ofReal_mul (by positivity),
            Real.inv_rpow hc₀.le, ← Real.rpow_mul hu0.le, one_div_mul_cancel hp.ne',
            Real.rpow_one, inv_mul_cancel₀ hu0.ne', ENNReal.ofReal_one])) ?_
      rw [Convex.luxemburgFunctional_apply]; refine le_sInf ?_; rintro _ ⟨c, hc, rfl, hcx⟩
      rw [hhom.smul x (by positivity), hueq, ← ENNReal.ofReal_mul (by positivity)] at hcx
      have h1 := ENNReal.ofReal_le_one.mp hcx
      rw [Real.inv_rpow hc.le, inv_mul_le_iff₀ (by positivity), mul_one] at h1
      exact ENNReal.ofReal_le_ofReal <| (Real.rpow_le_rpow hu0.le h1 h1p.le).trans_eq <| by
        rw [← Real.rpow_mul hc.le, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- If $\varrho$ is $p$-homogeneous ($p > 1$, $q^{-1} + p^{-1} = 1$), then $\varrho^*$ is
$q$-homogeneous. -/
theorem isPosHomogeneous_convexConjugate {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) {p q : ℝ} {ρ : V → ℝ≥0∞}
    (hhom : Convex.IsPosHomogeneous p ρ) (hp : 1 < p) (hpq : q⁻¹ + p⁻¹ = 1) :
    Convex.IsPosHomogeneous q (Convex.convexConjugate B ρ) := by
  have hconj : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, by linarith⟩
  have hp0 : 0 < p := zero_lt_one.trans hp; have hq0 : 0 < q := zero_lt_one.trans hconj.symm.lt
  have hle_pos {c : ℝ} (hc : 0 < c) (ψ : V') :
      ENNReal.ofReal (c ^ q) * Convex.convexConjugate B ρ ψ ≤
        Convex.convexConjugate B ρ (c • ψ) := by
    rw [Convex.convexConjugate_apply, ENNReal.mul_iSup]; refine iSup_le fun x ↦ ?_
    rw [mul_tsub_ofReal (c ^ q), ← ENNReal.ofReal_mul (by positivity),
      show c ^ q * B ψ x = B (c • ψ) ((c ^ (q - 1)) • x) by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
        rw [← Real.rpow_add_one hc.ne', sub_add_cancel],
      show ENNReal.ofReal (c ^ q) * ρ x = ρ ((c ^ (q - 1)) • x) by
        rw [hhom.smul x (by positivity), ← Real.rpow_mul hc.le,
          holderConj_mul_sub_one hp0 hq0 hpq], Convex.convexConjugate_apply]
    exact le_iSup (fun y : V ↦ ENNReal.ofReal (B (c • ψ) y) - ρ y) ((c ^ (q - 1)) • x)
  rw [Convex.isPosHomogeneous_iff]; intro φ c hc; rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [Real.zero_rpow hq0.ne', Convex.convexConjugate_zero]
  · refine le_antisymm ?_ (hle_pos hcpos φ)
    have hinv := hle_pos (inv_pos.mpr hcpos) (c • φ)
    rw [inv_smul_smul₀ hcpos.ne', Real.inv_rpow hcpos.le] at hinv
    have hmul := mul_le_mul_right hinv (ENNReal.ofReal (c ^ q))
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hcpos q).ne', ENNReal.ofReal_one, one_mul] at hmul

/-- For $1$-homogeneous $\varrho$, $\varrho^*(\varphi) = 0$ if
$\forall x,\, B(\varphi, x) \le \|x\|_L$ and $\infty$ otherwise. -/
theorem convexConjugate_of_isPosHomogeneous_one {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] (B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ) {ρ : V → ℝ≥0∞}
    (hhom : Convex.IsPosHomogeneous 1 ρ) (φ : V') :
    Convex.convexConjugate B ρ φ =
      @ite ℝ≥0∞ (∀ x : V, ENNReal.ofReal (B φ x) ≤ Convex.luxemburgFunctional ρ x)
        (Classical.propDecidable _) 0 ⊤ := by
  classical
  have hlux (x : V) : Convex.luxemburgFunctional ρ x = ρ x := by
    rw [luxemburgFunctional_eq_rpow zero_lt_one hhom x, div_one, ENNReal.rpow_one]
  split_ifs with hle
  · rw [Convex.convexConjugate_apply]
    exact le_antisymm (iSup_le fun x ↦ by rw [tsub_eq_zero_of_le ((hle x).trans_eq (hlux x))])
      bot_le
  · push Not at hle; obtain ⟨x, hx⟩ := hle; rw [hlux x] at hx; have hxfin := hx.ne_top
    have hBx : 0 < B φ x :=
      not_le.mp fun hle0 ↦ not_lt_bot (by rwa [ENNReal.ofReal_of_nonpos hle0] at hx)
    have hdiff : 0 < B φ x - (ρ x).toReal := sub_pos.mpr
      ((ENNReal.ofReal_lt_ofReal_iff hBx).mp (by rwa [ENNReal.ofReal_toReal hxfin]))
    rw [Convex.convexConjugate_apply]; refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    set c := ((r : ℝ) + 1) / (B φ x - (ρ x).toReal); have hc : 0 < c := by positivity
    refine le_trans ?_ (le_iSup (fun y : V ↦ ENNReal.ofReal (B φ y) - ρ y) (c • x))
    rw [map_smul, smul_eq_mul, hhom.smul x hc.le, Real.rpow_one, ← ENNReal.ofReal_toReal hxfin,
      ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_sub _ (by positivity),
      show c * B φ x - c * (ρ x).toReal = (r : ℝ) + 1 by
        rw [← mul_sub, div_mul_cancel₀ _ hdiff.ne'], ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Explicit Luxemburg and Orlicz power formulas for LSC grounded convex positively
$p$-homogeneous $\varrho$ ($1 < p < \infty$, $q^{-1} + p^{-1} = 1$). -/
theorem eq_orliczFunctional_rpow_of_isPosHomogeneous {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] {B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB : ∀ ℓ : V →L[ℝ] ℝ, ∃ φ : V', ∀ x : V, B φ x = ℓ x) {p q : ℝ} {ρ : V → ℝ≥0∞}
    (hρ : Convex.IsGroundedConvex ρ) (hhom : Convex.IsPosHomogeneous p ρ)
    (hlsc : LowerSemicontinuous ρ) (hp : 1 < p) (hpq : q⁻¹ + p⁻¹ = 1) (x : V) :
    Convex.luxemburgFunctional ρ x ^ p = ρ x ∧
      ρ x = ENNReal.ofReal ((q - 1) / q ^ p) * Convex.orliczFunctional B ρ x ^ p := by
  have hconj : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, by linarith⟩
  have hp0 : 0 < p := zero_lt_one.trans hp; have hq1 : 1 < q := hconj.symm.lt
  have hq0 : 0 < q := zero_lt_one.trans hq1
  refine ⟨by rw [luxemburgFunctional_eq_rpow hp0 hhom x, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one], ?_⟩
  have hcpos : 0 < (q - 1) / q ^ p := div_pos (sub_pos.mpr hq1) (Real.rpow_pos_of_pos hq0 p)
  by_cases hx : x ∈ Convex.modularCone ρ
  · set M := (Convex.orliczFunctional B ρ x).toReal; have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    have horl_eq : Convex.orliczFunctional B ρ x = ENNReal.ofReal M :=
      (ENNReal.ofReal_toReal (hρ.orliczFunctional_lt_top_of_mem_modularCone B hx).ne).symm
    have hle_orlicz {ψ : V'} (hψ : Convex.convexConjugate B ρ ψ ≤ 1) :
        ENNReal.ofReal (B ψ x) ≤ ENNReal.ofReal M :=
      horl_eq ▸ (Convex.orliczFunctional_apply B ρ x ▸ le_iSup₂
        (f := fun χ (_ : Convex.convexConjugate B ρ χ ≤ 1) ↦ ENNReal.ofReal (B χ x)) _ hψ)
    rw [horl_eq, ENNReal.ofReal_rpow_of_nonneg hM0 hp0.le, ← ENNReal.ofReal_mul hcpos.le]
    have hhom_dual := isPosHomogeneous_convexConjugate B hhom hp hpq; refine le_antisymm ?_ ?_
    · rw [← hρ.convexConjugate_convexConjugate_apply hB hlsc x, Convex.convexConjugate_apply]
      refine iSup_le fun φ ↦ ?_; rw [LinearMap.flip_apply]
      rcases eq_or_ne (Convex.convexConjugate B ρ φ) ⊤ with htop | hfin; · simp [htop]
      · rcases eq_or_ne (Convex.convexConjugate B ρ φ) 0 with h0 | hne0
        · have hBx0 : B φ x ≤ 0 := not_lt.mp fun hBp ↦ by
            have hle := hle_orlicz (ψ := ((M + 1) / B φ x) • φ)
              (by rw [hhom_dual.smul φ (by positivity), h0, mul_zero]; exact zero_le_one)
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hBp.ne'] at hle
            linarith [(ENNReal.ofReal_le_ofReal_iff hM0).mp hle]
          rw [ENNReal.ofReal_of_nonpos hBx0, zero_tsub]; exact bot_le
        · set u := (Convex.convexConjugate B ρ φ).toReal
          have hu0 : 0 < u := ENNReal.toReal_pos hne0 hfin
          have hueq : Convex.convexConjugate B ρ φ = ENNReal.ofReal u :=
            (ENNReal.ofReal_toReal hfin).symm
          set s := u ^ (1 / q); have hs0 : 0 < s := by positivity
          have hsq : s ^ q = u := by
            simp only [s, ← Real.rpow_mul hu0.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
          have hBsM : B φ x ≤ s * M := by
            have hle := hle_orlicz (ψ := s⁻¹ • φ) (by
              rw [hhom_dual.smul φ (by positivity), hueq, Real.inv_rpow hs0.le, hsq,
                ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hu0.ne',
                ENNReal.ofReal_one])
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hle
            exact (le_or_gt (B φ x) 0).elim (fun h ↦ h.trans (mul_nonneg hs0.le hM0)) fun _ ↦
              (inv_mul_le_iff₀ hs0).mp ((ENNReal.ofReal_le_ofReal_iff hM0).mp hle)
          have h1 := mul_le_mul_of_nonneg_left
            (Real.young_inequality_of_nonneg (div_nonneg hM0 hq0.le) hs0.le hconj) hq0.le
          rw [show q * (M / q * s) = s * M by field_simp [hq0.ne'], mul_add,
            Real.div_rpow hM0 hq0.le p, hsq, mul_div_cancel₀ _ hq0.ne',
            show q * (M ^ p / q ^ p / p) = (q / p) / q ^ p * M ^ p by ring,
            show q / p = q - 1 from (div_eq_iff hp0.ne').mpr
              (by linarith [holderConj_mul_sub_one hp0 hq0 hpq])] at h1
          rw [hueq, tsub_le_iff_right, ← ENNReal.ofReal_add (by positivity) hu0.le]
          exact ENNReal.ofReal_le_ofReal (by linarith)
    · rcases eq_or_lt_of_le hM0 with hMzero | hMpos
      · rw [← hMzero, Real.zero_rpow hp0.ne', mul_zero, ENNReal.ofReal_zero]; exact bot_le
      · have : NeBot (𝓝[<] M) := nhdsLT_neBot M
        have htend : Tendsto (fun a : ℝ ↦ ENNReal.ofReal ((q - 1) / q ^ p * a ^ p)) (𝓝[<] M)
            (𝓝 (ENNReal.ofReal ((q - 1) / q ^ p * M ^ p))) :=
          (ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.mul
            (Real.continuousAt_rpow_const M p (Or.inl hMpos.ne')))).tendsto.mono_left
            nhdsWithin_le_nhds
        refine le_of_tendsto htend ?_; filter_upwards [Ioo_mem_nhdsLT hMpos] with a ⟨ha0, haM⟩
        have halt := horl_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hMpos).mpr haM
        rw [Convex.orliczFunctional_apply, lt_iSup_iff] at halt
        obtain ⟨φ, hφlt⟩ := halt; obtain ⟨hφ1, hBφa⟩ := lt_iSup_iff.mp hφlt
        have haB : a < B φ x :=
          not_le.mp fun hle ↦ not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hBφa
        set t := (a / q) ^ (p - 1); have ht0 : 0 < t := by positivity
        have htq : t ^ q = a ^ p / q ^ p := by
          simp only [t, ← Real.rpow_mul (by positivity : 0 ≤ a / q),
            show (p - 1) * q = p by linarith [holderConj_mul_sub_one hp0 hq0 hpq],
            Real.div_rpow ha0.le hq0.le p]
        have hta : t * a = q * (a ^ p / q ^ p) := by
          rw [show t * a = q * ((a / q) ^ (p - 1) * (a / q)) by
            simp only [t]; field_simp [hq0.ne'], ← Real.rpow_add_one (by positivity : a / q ≠ 0),
            sub_add_cancel, Real.div_rpow ha0.le hq0.le p]
        rw [← hρ.convexConjugate_convexConjugate_apply hB hlsc x, Convex.convexConjugate_apply]
        refine le_trans ?_ (le_iSup (fun ψ : V' ↦
          ENNReal.ofReal (B.flip x ψ) - Convex.convexConjugate B ρ ψ) (t • φ))
        rw [LinearMap.flip_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        refine le_trans ?_ (tsub_le_tsub (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left haB.le ht0.le))
          ((hhom_dual.smul φ ht0.le).symm ▸
            (mul_le_mul_right hφ1 (ENNReal.ofReal (t ^ q))).trans_eq (mul_one _)))
        rw [← ENNReal.ofReal_sub _ (by positivity), hta, htq]
        exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  · rw [top_le_iff.mp (not_lt.mp ((Convex.mem_modularDomain_iff ρ x).not.mp fun hdom ↦
        hx (hρ.modularDomain_subset_modularCone hdom))), not_ne_iff.mp fun hne ↦ hx
        ((hρ.mem_modularCone_iff_orliczFunctional_lt_top hB hlsc x).mp
          (lt_top_iff_ne_top.mpr hne)), ENNReal.top_rpow_of_pos hp0,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcpos).ne']

/-- For $1$-homogeneous $\varrho$, $\|x\|_L = \varrho(x) = \|x\|_{O, \varrho}$. -/
theorem eq_orliczFunctional_of_isPosHomogeneous_one {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] {B : V' →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB : ∀ ℓ : V →L[ℝ] ℝ, ∃ φ : V', ∀ x : V, B φ x = ℓ x) {ρ : V → ℝ≥0∞}
    (hρ : Convex.IsGroundedConvex ρ) (hhom : Convex.IsPosHomogeneous 1 ρ)
    (hlsc : LowerSemicontinuous ρ) (x : V) :
    Convex.luxemburgFunctional ρ x = ρ x ∧ ρ x = Convex.orliczFunctional B ρ x := by
  have hlux : Convex.luxemburgFunctional ρ x = ρ x := by
    rw [luxemburgFunctional_eq_rpow zero_lt_one hhom x, div_one, ENNReal.rpow_one]
  refine ⟨hlux, le_antisymm (hlux ▸ hρ.luxemburgFunctional_le_orliczFunctional hB hlsc x) ?_⟩
  rw [Convex.orliczFunctional_apply]; refine iSup₂_le fun φ hφ ↦ ?_
  rw [convexConjugate_of_isPosHomogeneous_one B hhom φ] at hφ; classical
  split_ifs at hφ with hle
  exacts [(hle x).trans_eq hlux, absurd (top_le_iff.mp hφ) ENNReal.one_ne_top]

/-! ### 8. Lemma 2.9: Midpoint-Contraction Convexity Estimate -/

/-- Midpoint-contraction inequality for globally convex real-valued functions. -/
theorem convex_add_smul_add_sub_smul_le {V : Type*} [AddCommGroup V] [Module ℝ V] {f : V → ℝ}
    (hf : ConvexOn ℝ univ f) (x y : V) {c : ℝ} (hc : |c| ≤ 1) :
    f (x + c • y) + f (x - c • y) ≤ f (x + y) + f (x - y) :=
  hf.add_smul_add_sub_smul_le x y hc

end Papers.arxiv_2507_03426

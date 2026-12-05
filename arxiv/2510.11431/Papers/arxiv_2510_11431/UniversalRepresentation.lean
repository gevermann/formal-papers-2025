module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Fu, "A minimal and universal
   representation of fermionic wavefunctions (fermions = bosons + one)", arXiv:2510.11431 (v1),
   https://arxiv.org/abs/2510.11431. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11431.MultisymmetricPowerSums
public import Papers.arxiv_2510_11431.SignatureEncoders
public import Papers.arxiv_2510_11431.SymmetryAndLifting

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Universal Parity-Graded Representation of Fermionic Wavefunctions

This module formalizes Section 3 of Liang Fu, *"A minimal and universal representation of
fermionic wavefunctions (fermions = bosons + one)"* (`arXiv:2510.11431v1`).

## Main declarations

* `Papers.arxiv_2510_11431.parityGradedEval`: the parity-graded representation ansatz
  $\psi(\bm R) = \frac{1}{2}\bigl(f(\bm\xi(\bm R), \bm\eta(\bm R)) -
  f(\bm\xi(\bm R), -\bm\eta(\bm R))\bigr)$ (Eq. `\eqref{psi-f}`).
* `Papers.arxiv_2510_11431.parityGradedEval_isAntisymmetricOn`: automatic fermionic
  antisymmetry for *any* unconstrained function $f$ on feature space when $\bm\xi$ is symmetric
  and $\bm\eta$ is antisymmetric.
* `Papers.arxiv_2510_11431.universal_parity_graded_representation`: main universality theorem
  proving that every continuous antisymmetric function $\psi : \Omega \to \mathbb{C}$ on a
  compact $S_N$-invariant domain $\Omega$ admits an exact parity-graded representation via a
  globally continuous function $f(\bm\xi, \bm\eta)$.
* `Papers.arxiv_2510_11431.universal_parity_graded_representation_explicit`,
  `Papers.arxiv_2510_11431.universal_parity_graded_representation_twoDim`,
  `Papers.arxiv_2510_11431.universal_parity_graded_representation_reciprocal`: explicit
  realizations using multisymmetric power sums ($m = \binom{N+d}{d} - 1$) and minimal signature
  encoders ($c = 2$ in $d = 2$, and $c = 1$ on reciprocal lattices in any dimension $d$).
* `Papers.arxiv_2510_11431.laughlinWavefunction`,
  `Papers.arxiv_2510_11431.laughlinSignature`,
  `Papers.arxiv_2510_11431.complexPowerSum`,
  `Papers.arxiv_2510_11431.hankelPowerSumMatrix`,
  `Papers.arxiv_2510_11431.hankel_det_eq_vandermonde_sq`,
  `Papers.arxiv_2510_11431.laughlin_wavefunction_parity_graded`: exact Hankel-determinant
  parity-graded representation of the $\nu = 1/3$ Laughlin wavefunction (Eqs. (16)–(17)).

## Source correspondence

* `main.tex` (`arXiv:2510.11431v1`), Section 3
  Eqs. `\eqref{eq:tPsi}`–`\eqref{psi-f}` and Eqs. (16)–(17) (lines 261–317).
-/

public section

namespace Papers.arxiv_2510_11431

open Equiv Finset Matrix Set Topology

section ParityGradedRepresentation

/-- Parity-graded representation operator (`main.tex` Eq. `\eqref{psi-f}`, line 298):
$$\mathcal{R}_{\bm\xi, \bm\eta}(f)(\bm R) =
\frac{f(\bm\xi(\bm R), \bm\eta(\bm R)) - f(\bm\xi(\bm R), -\bm\eta(\bm R))}{2}.$$ -/
@[expose] def parityGradedEval {α β V E : Type*} [Neg V] [AddCommGroup E] [Module ℚ E]
    {N : ℕ} (ξ : (Fin N → α) → β) (η : (Fin N → α) → V) (f : β × V → E)
    (R : Fin N → α) : E :=
  (1 / 2 : ℚ) • (f (ξ R, η R) - f (ξ R, -η R))

@[simp]
lemma parityGradedEval_apply {α β V E : Type*} [Neg V] [AddCommGroup E] [Module ℚ E]
    {N : ℕ} (ξ : (Fin N → α) → β) (η : (Fin N → α) → V) (f : β × V → E)
    (R : Fin N → α) :
    parityGradedEval ξ η f R = (1 / 2 : ℚ) • (f (ξ R, η R) - f (ξ R, -η R)) :=
  rfl

lemma parityGradedEval_complex_apply {α β V : Type*} [Neg V] {N : ℕ}
    (ξ : (Fin N → α) → β) (η : (Fin N → α) → V) (f : β × V → ℂ) (R : Fin N → α) :
    parityGradedEval ξ η f R = (f (ξ R, η R) - f (ξ R, -η R)) / 2 := by
  simp only [parityGradedEval, Rat.smul_def, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  ring

/-- **Automatic Fermionic Antisymmetry** (`main.tex` line 302): for *any* unconstrained
function $f : \beta \times V \to E$, any $S_N$-invariant feature map $\bm\xi$, and any
antisymmetric signature map $\bm\eta$, `parityGradedEval ξ η f` is automatically antisymmetric
on $\Omega$. -/
theorem parityGradedEval_isAntisymmetricOn {α β V E : Type*} [AddCommGroup V]
    [AddCommGroup E] [Module ℚ E] {N : ℕ} {Ω : Set (Fin N → α)}
    {ξ : (Fin N → α) → β} (hξ : IsSymmetricOn Ω ξ)
    {η : (Fin N → α) → V} (hη : IsAntisymmetricOn Ω η) (f : β × V → E) :
    IsAntisymmetricOn Ω (parityGradedEval ξ η f) := by
  rw [isAntisymmetricOn_iff_permAction_eq]
  intro σ R hR
  have hξσ : ξ (permAction σ R) = ξ R := hξ σ hR
  have hησ : η (permAction σ R) = (Perm.sign σ : ℤ) • η R :=
    (isAntisymmetricOn_iff_permAction_eq.mp hη) σ hR
  simp only [parityGradedEval, hξσ, hησ]
  cases Int.units_eq_one_or (Perm.sign σ) with
  | inl hpos =>
    simp [hpos]
  | inr hneg =>
    simp only [hneg, Units.val_neg, Units.val_one, neg_smul, one_zsmul, neg_neg]
    rw [← smul_neg]
    congr 1
    abel

/-- Continuity of `parityGradedEval ξ η f` on $\Omega$ when $f$, $\bm\xi$, and $\bm\eta$ are
continuous. -/
theorem parityGradedEval_continuousOn {α β V : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommGroup V] [TopologicalSpace V] [ContinuousNeg V] {N : ℕ}
    {Ω : Set (Fin N → α)} {ξ : (Fin N → α) → β} (hξ : ContinuousOn ξ Ω)
    {η : (Fin N → α) → V} (hη : ContinuousOn η Ω)
    {f : β × V → ℂ} (hf : Continuous f) :
    ContinuousOn (parityGradedEval ξ η f) Ω := by
  have h1 : ContinuousOn (fun R ↦ f (ξ R, η R)) Ω :=
    hf.comp_continuousOn (hξ.prodMk hη)
  have h2 : ContinuousOn (fun R ↦ f (ξ R, -η R)) Ω :=
    hf.comp_continuousOn (hξ.prodMk hη.neg)
  exact ((h1.sub h2).div_const 2).congr fun R _ ↦ parityGradedEval_complex_apply ξ η f R

/-- **Universal Parity-Graded Representation Theorem** (`main.tex` Section 3, Eq. `\eqref{psi-f}`,
lines 294–304):

Let $\Omega \subseteq \alpha^N$ be a compact $S_N$-invariant domain, let $\bm\xi : \alpha^N \to W$
be a continuous set embedding into a normed space $W$, and let
$\bm\eta : \alpha^N \to V$ be a continuous signature encoder into a finite-dimensional normed
real space $V$. Then every continuous antisymmetric wavefunction $\psi : \alpha^N \to \mathbb{C}$
on $\Omega$ can be represented as
$$\psi(\bm R) = \frac{f(\bm\xi(\bm R), \bm\eta(\bm R)) - f(\bm\xi(\bm R), -\bm\eta(\bm R))}{2}$$
for a globally continuous function $f : W \times V \to \mathbb{C}$ on feature space. -/
theorem universal_parity_graded_representation {α W V : Type*} [PseudoMetricSpace α] [T2Space α]
    [NormedAddCommGroup W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {N : ℕ} {Ω : Set (Fin N → α)} (hΩ_comp : IsCompact Ω) (hΩ_inv : IsPermInvariantSet Ω)
    {ξ : (Fin N → α) → W} (hξ : IsSetEmbeddingOn Ω ξ)
    {η : (Fin N → α) → V} (hη : IsSignatureEncoderOn Ω η)
    {ψ : (Fin N → α) → ℂ} (hψ_anti : IsAntisymmetricOn Ω ψ)
    (hψ_cont : ContinuousOn ψ Ω) :
    ∃ f : W × V → ℂ, Continuous f ∧
      ∀ R ∈ Ω, parityGradedEval ξ η f R = ψ R := by
  obtain ⟨_Ψ, Ψ₀, _hΨ_cont, hΨ₀_cont, hΨ_sec, _hΨ_odd, _hΨ_perm, hΨ₀_symm, hΨ_decomp⟩ :=
    fermion_boson_lifting hΩ_comp hΩ_inv hη hψ_anti hψ_cont
  have himg_comp : IsCompact (η '' Ω) := hΩ_comp.image_of_continuousOn hη.continuousOn
  obtain ⟨M, hM⟩ := himg_comp.isBounded.subset_closedBall (0 : V)
  let r : ℝ := max M 1
  have hη_ball : ∀ {R : Fin N → α}, R ∈ Ω → η R ∈ Metric.closedBall (0 : V) r := by
    intro R hR
    have h1 := hM (mem_image_of_mem η hR)
    rw [Metric.mem_closedBall] at h1 ⊢
    exact h1.trans (le_max_left M 1)
  have hneg_η_ball : ∀ {R : Fin N → α}, R ∈ Ω → -η R ∈ Metric.closedBall (0 : V) r := by
    intro R hR
    have h1 := hη_ball hR
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg]
    exact h1
  let B : Set V := Metric.closedBall (0 : V) r
  have hB_comp : IsCompact B := isCompact_closedBall (0 : V) r
  let D : Set (Ω × V) := Set.univ ×ˢ B
  have : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ_comp
  have hD_comp : IsCompact D := isCompact_univ.prod hB_comp
  let Φ : Ω × V → W × V := fun p ↦ (ξ p.1.1, p.2)
  have hΦ_cont : Continuous Φ :=
    ((continuousOn_iff_continuous_domRestrict.mp hξ.continuousOn).comp continuous_fst).prodMk
      continuous_snd
  let K : Set (W × V) := Φ '' D
  have hK_comp : IsCompact K := hD_comp.image hΦ_cont
  have hK_closed : IsClosed K := hK_comp.isClosed
  let Φ_res : D → K := fun x ↦ ⟨Φ x.1, mem_image_of_mem Φ x.2⟩
  have hΦ_res_cont : Continuous Φ_res := (hΦ_cont.comp continuous_subtype_val).codRestrict _
  have hΦ_res_surj : Function.Surjective Φ_res := by
    rintro ⟨y, p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  let f₀_fun : K → ℂ := fun y ↦ Ψ₀ (Classical.choose y.2)
  have hf₀_eq : ∀ x : D, f₀_fun (Φ_res x) = Ψ₀ x.1 := by
    intro x
    have hspec := Classical.choose_spec (Φ_res x).2
    have hpair := Prod.mk.inj hspec.2
    have hξ_eq : ξ (Classical.choose (Φ_res x).2).1.1 = ξ x.1.1.1 := hpair.1
    have hv_eq : (Classical.choose (Φ_res x).2).2 = x.1.2 := hpair.2
    obtain ⟨σ, hσ⟩ := (hξ.separates_orbits (Classical.choose (Φ_res x).2).1.2 x.1.1.2).mp hξ_eq
    have hR_eq : x.1.1 = ⟨permAction σ (Classical.choose (Φ_res x).2).1.1,
        hΩ_inv σ (Classical.choose (Φ_res x).2).1.2⟩ := Subtype.ext hσ
    change Ψ₀ (Classical.choose (Φ_res x).2) = Ψ₀ (x.1.1, x.1.2)
    rw [hR_eq, ← hv_eq, hΨ₀_symm]
  have hf₀_cont : Continuous f₀_fun := by
    have : CompactSpace D := isCompact_iff_compactSpace.mp hD_comp
    have hquot : Topology.IsQuotientMap Φ_res :=
      hΦ_res_cont.isClosedMap.isQuotientMap hΦ_res_cont hΦ_res_surj
    rw [hquot.continuous_iff]
    have hcomp : f₀_fun ∘ Φ_res = fun x : D ↦ Ψ₀ x.1 := funext hf₀_eq
    rw [hcomp]
    exact hΨ₀_cont.comp continuous_subtype_val
  let f₀ : C(K, ℂ) := ⟨f₀_fun, hf₀_cont⟩
  obtain ⟨g, hg⟩ := f₀.exists_restrict_eq hK_closed
  have hg_on : ∀ (R : Fin N → α) (hR : R ∈ Ω) {v : V}, v ∈ B →
      g (ξ R, v) = Ψ₀ (⟨R, hR⟩, v) := by
    intro R hR v hv
    let x : D := ⟨(⟨R, hR⟩, v), ⟨trivial, hv⟩⟩
    have h1 : g (Φ_res x) = f₀ (Φ_res x) := DFunLike.congr_fun hg (Φ_res x)
    exact h1.trans (hf₀_eq x)
  refine ⟨g, g.continuous, fun R hR ↦ ?_⟩
  rw [parityGradedEval_complex_apply, hg_on R hR (hη_ball hR), hg_on R hR (hneg_η_ball hR),
    ← hΨ_decomp ⟨R, hR⟩ (η R), hΨ_sec R hR]

/-- **Explicit Multisymmetric Power-Sum Parity-Graded Representation** (`main.tex` Section 3,
lines 283–305): using the $m = \binom{N+d}{d} - 1$ multisymmetric power sums
`multisymmetricPowerSumMap d N`, any continuous antisymmetric function on a compact
$S_N$-invariant domain $\Omega \subseteq (\mathbb{R}^d)^N$ is represented via a continuous
function on $\mathbb{R}^m \times V$. -/
theorem universal_parity_graded_representation_explicit {d N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Set (Fin N → EuclideanSpace ℝ (Fin d))}
    (hΩ_comp : IsCompact Ω) (hΩ_inv : IsPermInvariantSet Ω)
    {η : (Fin N → EuclideanSpace ℝ (Fin d)) → V} (hη : IsSignatureEncoderOn Ω η)
    {ψ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℂ}
    (hψ_anti : IsAntisymmetricOn Ω ψ) (hψ_cont : ContinuousOn ψ Ω) :
    ∃ f : (MultiIndex d N → ℝ) × V → ℂ, Continuous f ∧
      ∀ R ∈ Ω, parityGradedEval (multisymmetricPowerSumMap d N) η f R = ψ R :=
  universal_parity_graded_representation hΩ_comp hΩ_inv
    (isSetEmbedding_multisymmetricPowerSumMap d N Ω) hη hψ_anti hψ_cont

/-- **Minimal $d = 2$ Planar Parity-Graded Representation** (`main.tex` Sections 2.1 and 3):
in spatial dimension $d = 2$, combining the planar Vandermonde encoder ($c = 2$ real
antisymmetric features) with the $m = \binom{N+2}{2} - 1$ multisymmetric power sums yields a
continuous parity-graded representation on $\mathbb{R}^{m + 2}$. -/
theorem universal_parity_graded_representation_twoDim {N : ℕ}
    {Ω : Set (Fin N → EuclideanSpace ℝ (Fin 2))}
    (hΩ_comp : IsCompact Ω) (hΩ_inv : IsPermInvariantSet Ω)
    {ψ : (Fin N → EuclideanSpace ℝ (Fin 2)) → ℂ}
    (hψ_anti : IsAntisymmetricOn Ω ψ) (hψ_cont : ContinuousOn ψ Ω) :
    ∃ f : (MultiIndex 2 N → ℝ) × EuclideanSpace ℝ (Fin 2) → ℂ, Continuous f ∧
      ∀ R ∈ Ω,
        parityGradedEval (multisymmetricPowerSumMap 2 N) planarVandermondeEncoder f R = ψ R :=
  universal_parity_graded_representation_explicit hΩ_comp hΩ_inv
    (isSignatureEncoder_planarVandermondeEncoder Ω) hψ_anti hψ_cont

/-- **All-Dimension Periodic / Reciprocal-Lattice Parity-Graded Representation** (`main.tex`
Subsection 2.2 & Section 3, line 262): for any finite $S_N$-invariant domain
$\Omega_K \subseteq (\mathbb{Z}^d)^N$ in arbitrary spatial dimension $d$, using the scalar
($c = 1$) reciprocal-lattice signature encoder $\eta(\mathbf{K}) = \prod_{i < j} \langle
\mathbf{w}, \mathbf{k}_i - \mathbf{k}_j \rangle$ for an incommensurate vector $\mathbf{w}$,
every antisymmetric reciprocal-space wavefunction $\tilde{\psi}$ admits a continuous
parity-graded representation with a single ($c = 1$) antisymmetric feature. -/
theorem universal_parity_graded_representation_reciprocal {d N : ℕ} (B : ReciprocalBasis d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : IsIncommensurate B w)
    {Ω : Set (Fin N → Fin d → ℤ)} (hΩ_fin : Ω.Finite) (hΩ_inv : IsPermInvariantSet Ω)
    {ψ : (Fin N → Fin d → ℤ) → ℂ} (hψ_anti : IsAntisymmetricOn Ω ψ) :
    ∃ f : (MultiIndex d N → ℝ) × ℝ → ℂ, Continuous f ∧
      ∀ K ∈ Ω,
        parityGradedEval
          (fun K' : Fin N → Fin d → ℤ ↦
            multisymmetricPowerSumMap d N fun i ↦ B.reciprocalVector (K' i))
          (reciprocalSignatureEncoder B w) f K = ψ K := by
  let embK : (Fin N → Fin d → ℤ) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
    fun K' i ↦ B.reciprocalVector (K' i)
  have hemb_inj : Function.Injective embK := by
    intro K₁ K₂ h
    ext i l
    have hi : B.reciprocalVector (K₁ i) = B.reciprocalVector (K₂ i) := congr_fun h i
    have hsub : B.reciprocalVector (K₁ i - K₂ i) = 0 := by
      have hlin : B.reciprocalVector (K₁ i - K₂ i) =
          B.reciprocalVector (K₁ i) - B.reciprocalVector (K₂ i) := by
        simp [ReciprocalBasis.reciprocalVector_apply, sub_smul, Finset.sum_sub_distrib]
      rw [hlin, hi, sub_self]
    have h0 : K₁ i - K₂ i = 0 :=
      hw.eq_zero_of_inner_eq_zero (by rw [hsub, inner_zero_right])
    exact sub_eq_zero.mp (congr_fun h0 l)
  have hξ_emb : IsSetEmbeddingOn Ω (fun K' ↦ multisymmetricPowerSumMap d N (embK K')) := by
    refine ⟨continuous_of_discreteTopology.continuousOn, ?_, ?_⟩
    · intro σ K _
      exact multisymmetricPowerSumMap_isSymmetric d N Set.univ σ (mem_univ (embK K))
    · intro K K' _ _
      rw [multisymmetricPowerSumMap_separates_orbits]
      constructor
      · rintro ⟨σ, hσ⟩
        refine ⟨σ, ?_⟩
        exact hemb_inj hσ
      · rintro ⟨σ, rfl⟩
        exact ⟨σ, rfl⟩
  exact universal_parity_graded_representation hΩ_fin.isCompact hΩ_inv hξ_emb
    (isSignatureEncoder_reciprocalSignatureEncoder B hw Ω) hψ_anti
    continuous_of_discreteTopology.continuousOn

end ParityGradedRepresentation

section LaughlinExample

/-- The $\nu = 1/3$ Laughlin wavefunction in $d = 2$:
$$\psi_{1/3}(z_1, \dots, z_N) = \prod_{i < j} (z_i - z_j)^3
\exp\!\left(-\frac{1}{2}\sum_{i=1}^N |z_i|^2\right)$$
(`main.tex` Section 3, line 307). -/
noncomputable def laughlinWavefunction (N : ℕ) (z : Fin N → ℂ) : ℂ :=
  (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z i - z j) ^ 3) *
    Complex.exp (-((∑ i : Fin N, (Complex.normSq (z i) : ℂ)) / 2))

/-- Signature encoder $\eta_1 + i\eta_2 = \prod_{i < j} (z_i - z_j)
\exp(-\frac{1}{2}\sum_i |z_i|^2)$ used for the $\nu = 1/3$ Laughlin wavefunction
(`main.tex` line 307). -/
noncomputable def laughlinSignature (N : ℕ) (z : Fin N → ℂ) : ℂ :=
  (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z i - z j)) *
    Complex.exp (-((∑ i : Fin N, (Complex.normSq (z i) : ℂ)) / 2))

/-- Complex $k$-th power sum $\xi_k = \sum_{i=1}^N z_i^k$ (`main.tex` line 308). -/
@[expose] def complexPowerSum (k : ℕ) {N : ℕ} (z : Fin N → ℂ) : ℂ :=
  ∑ i : Fin N, z i ^ k

/-- $N \times N$ Hankel matrix $[\xi_{i+j-2}]_{1 \le i,j \le N}$ indexed by `Fin N` as
$H_{i,j} = \xi_{i + j}$ (`main.tex` Eq. (16), line 309). -/
@[expose] def hankelPowerSumMatrix (N : ℕ) (ξ : ℕ → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j : Fin N ↦ ξ (i.val + j.val)

/-- **Hankel Determinant Identity** (`main.tex` Eq. (16), line 309):
$$\det [\xi_{i+j-2}]_{1 \le i,j \le N} = \prod_{1 \le i < j \le N} (z_i - z_j)^2.$$ -/
theorem hankel_det_eq_vandermonde_sq (N : ℕ) (z : Fin N → ℂ) :
    (hankelPowerSumMatrix N (fun k ↦ complexPowerSum k z)).det =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z i - z j) ^ 2 := by
  have hmul : hankelPowerSumMatrix N (fun k ↦ complexPowerSum k z) =
      (Matrix.vandermonde z)ᵀ * Matrix.vandermonde z := by
    ext i j
    simp only [hankelPowerSumMatrix, Matrix.of_apply, complexPowerSum, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.vandermonde_apply, ← pow_add]
  rw [hmul, Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_vandermonde]
  have hsq : ∀ (s : Finset (Fin N)) (f : Fin N → ℂ),
      (∏ a ∈ s, f a) ^ 2 = ∏ a ∈ s, (f a) ^ 2 := fun s f ↦ (Finset.prod_pow s 2 f).symm
  rw [hsq]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hsq]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  ring

/-- **Exact Parity-Graded Representation of the $\nu = 1/3$ Laughlin Wavefunction**
(`main.tex` Eq. (17), line 314):
$$\psi_{1/3}(z_1, \dots, z_N) = (\eta_1 + i \eta_2) \det[\xi_{i+j-2}]_{1 \le i,j \le N}.$$ -/
theorem laughlin_wavefunction_parity_graded (N : ℕ) (z : Fin N → ℂ) :
    laughlinWavefunction N z =
      laughlinSignature N z *
        (hankelPowerSumMatrix N (fun k ↦ complexPowerSum k z)).det := by
  rw [hankel_det_eq_vandermonde_sq]
  simp only [laughlinWavefunction, laughlinSignature]
  have hprod : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z i - z j)) *
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z i - z j) ^ 2) =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z i - z j) ^ 3 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  calc
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z i - z j) ^ 3) *
        Complex.exp (-((∑ i : Fin N, (Complex.normSq (z i) : ℂ)) / 2)) =
      ((∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z i - z j)) *
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z i - z j) ^ 2)) *
        Complex.exp (-((∑ i : Fin N, (Complex.normSq (z i) : ℂ)) / 2)) := by
      rw [hprod]
    _ = ((∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z i - z j)) *
        Complex.exp (-((∑ i : Fin N, (Complex.normSq (z i) : ℂ)) / 2))) *
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z i - z j) ^ 2) := by
      ring

end LaughlinExample

end Papers.arxiv_2510_11431

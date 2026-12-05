module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bychkov, Alexey Litvinov, "On dual
   regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models", arXiv:2505.22589 (v2),
   https://arxiv.org/abs/2505.22589, DOI: https://doi.org/10.1007/JHEP10(2025)080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.DynkinIndex
public import PaperLib.Algebra.Lie.YangBaxter
public import PaperLib.Geometry.Lie.BiInvariant
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Lax Integrability, Modified Classical Yang–Baxter Equation, and 1-Loop RG Flows

Formalization of Sections 2.1 and 2.2 of Alexey Bychkov and Alexey Litvinov, *"On dual regime in
Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models"*, `arXiv:2505.22589v2`, under standard Lean
axioms:

1. **Principal Chiral Model (PCM) Lax integrability**: light-cone Maurer–Cartan flatness and
   current conservation, the spectral-parameter Lax connection `pcmLaxPlus`/`pcmLaxMinus`, and
   the equivalence `pcmLax_flat_iff` between zero curvature for all spectral parameters
   $z \neq \pm 1$ and the classical PCM equations of motion.
2. **Einstein Killing–Ricci identity and 1-loop asymptotic freedom**: derivation of the Einstein
   relation $\mathrm{Ric} = h^\vee G$ on a Lie group with $\mathrm{ad}$-invariant metric from
   `CovariantDerivative.IsLeviCivitaConnection.ricciTensor_one` and `LieHom.HasFormRatio`, together
   with the 1-loop running coupling ODE and ultraviolet asymptotic freedom as $t \to -\infty$.
3. **Symmetric-space $G/H$ sigma model Lax integrability**: $\mathbb{Z}_2$-graded involutive
   decomposition $\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m}$ via
   `LieEquiv.IsInvolutive.isSymmetricDecomposition`, both the Euclidean and light-cone spectral
   Lax connections, and the equivalence `symmLax_flat_iff` between spectral flatness and the
   coupled $\mathfrak{h}$-curvature and $\mathfrak{m}$-covariant conservation equations.
4. **Yang–Baxter PCM, modified classical Yang–Baxter equation, and Drinfeld–Jimbo $r$-matrix**:
   adjoint-dressed operator `dressedR`, invariance of `LinearMap.IsMYBE` and skew-adjointness,
   Klimčík's exact algebraic identity equating flatness of the deformed currents to the modified
   classical Yang–Baxter equation (with the corrected minus sign on the linear $R$-term), the
   general triangular and concrete $\mathfrak{sl}_2$ Drinfeld–Jimbo $r$-matrices, the non-split
   cubic relation $R^3 = -R$ and exact resolvent formula, and the 1-loop RG invariant
   $\eta(t) \lambda^2(t)$.
5. **Yang–Baxter $G/H$ Lax connection and 1-loop RG flow**: deformed symmetric-space Lax pair
   `ybSymmLaxPlus`/`ybSymmLaxMinus`, exact solution $\kappa(t) = -\tanh(C \hbar t)$ of the 1-loop
   RG ODE $\dot{\kappa} = C \hbar (\kappa^2 - 1)$, non-deformed $\hbar \to 0$ scaling limit, and
   ultraviolet exponential expansion around $\kappa \to 1$ as $t \to -\infty$.
-/

public section

namespace Papers.arxiv_2505_22589

open Bundle Manifold VectorField
open LinearMap (BilinForm)
open LieAlgebra
open scoped ContDiff Manifold

/-! ## 1. Principal Chiral Model Lax Integrability -/

section PCMLax

variable {𝕜 𝔤 : Type*} [CommRing 𝕜] [LieRing 𝔤] [LieAlgebra 𝕜 𝔤]

/-- Light-cone zero-curvature expression $\partial_+ A_- - \partial_- A_+ + [A_+, A_-]$ for a
$\mathfrak{g}$-valued connection $(A_+, A_-)$ with cross-derivatives $(d_{+-}, d_{-+})$. -/
def mcZeroCurvature (dPlusMinus dMinusPlus APlus AMinus : 𝔤) : 𝔤 :=
  dPlusMinus - dMinusPlus + ⁅APlus, AMinus⁆

theorem mcZeroCurvature_def : mcZeroCurvature (𝔤 := 𝔤) =
    fun dPlusMinus dMinusPlus APlus AMinus ↦ dPlusMinus - dMinusPlus + ⁅APlus, AMinus⁆ := by rfl

@[simp] theorem mcZeroCurvature_apply (dPlusMinus dMinusPlus APlus AMinus : 𝔤) :
    mcZeroCurvature dPlusMinus dMinusPlus APlus AMinus =
      dPlusMinus - dMinusPlus + ⁅APlus, AMinus⁆ := by rfl

/-- Reversing light-cone orientation negates `mcZeroCurvature`, matching the opposite sign
convention $\partial_- A_+ - \partial_+ A_- + [A_-, A_+] = 0$. -/
theorem mcZeroCurvature_swap (dPlusMinus dMinusPlus APlus AMinus : 𝔤) :
    mcZeroCurvature dMinusPlus dPlusMinus AMinus APlus =
      -mcZeroCurvature dPlusMinus dMinusPlus APlus AMinus := by
  simp only [mcZeroCurvature_apply]; rw [← lie_skew APlus AMinus]; abel

/-- Light-cone current conservation $\partial_+ j_- + \partial_- j_+ = 0$. -/
def IsLightConeConserved (dPlusMinus dMinusPlus : 𝔤) : Prop := dPlusMinus + dMinusPlus = 0

theorem isLightConeConserved_def (dPlusMinus dMinusPlus : 𝔤) :
    IsLightConeConserved dPlusMinus dMinusPlus ↔ dPlusMinus + dMinusPlus = 0 := by rfl

@[simp] theorem isLightConeConserved_iff (dPlusMinus dMinusPlus : 𝔤) :
    IsLightConeConserved dPlusMinus dMinusPlus ↔ dPlusMinus + dMinusPlus = 0 := by rfl

/-- Light-cone Maurer–Cartan flatness $\partial_+ j_- - \partial_- j_+ + [j_+, j_-] = 0$. -/
def IsMaurerCartanFlat (dPlusMinus dMinusPlus jPlus jMinus : 𝔤) : Prop :=
  mcZeroCurvature dPlusMinus dMinusPlus jPlus jMinus = 0

theorem isMaurerCartanFlat_def (dPlusMinus dMinusPlus jPlus jMinus : 𝔤) :
    IsMaurerCartanFlat dPlusMinus dMinusPlus jPlus jMinus ↔
      mcZeroCurvature dPlusMinus dMinusPlus jPlus jMinus = 0 := by rfl

@[simp] theorem isMaurerCartanFlat_iff (dPlusMinus dMinusPlus jPlus jMinus : 𝔤) :
    IsMaurerCartanFlat dPlusMinus dMinusPlus jPlus jMinus ↔
      dPlusMinus - dMinusPlus + ⁅jPlus, jMinus⁆ = 0 := by rfl

end PCMLax

section PCMLaxField

variable {𝕜 𝔤 : Type*} [Field 𝕜] [LieRing 𝔤] [LieAlgebra 𝕜 𝔤]

/-- Positive light-cone component $L_+(z) = (1 - z)^{-1} j_+$ of the PCM Lax connection. -/
def pcmLaxPlus (z : 𝕜) (jPlus : 𝔤) : 𝔤 := (1 - z)⁻¹ • jPlus

theorem pcmLaxPlus_def (z : 𝕜) : pcmLaxPlus (𝔤 := 𝔤) z = fun jPlus ↦ (1 - z)⁻¹ • jPlus := by rfl

@[simp] theorem pcmLaxPlus_apply (z : 𝕜) (jPlus : 𝔤) : pcmLaxPlus z jPlus = (1 - z)⁻¹ • jPlus := by
  rfl

/-- Negative light-cone component $L_-(z) = (1 + z)^{-1} j_-$ of the PCM Lax connection. -/
def pcmLaxMinus (z : 𝕜) (jMinus : 𝔤) : 𝔤 := (1 + z)⁻¹ • jMinus

theorem pcmLaxMinus_def (z : 𝕜) : pcmLaxMinus (𝔤 := 𝔤) z = fun jMinus ↦ (1 + z)⁻¹ • jMinus := by
  rfl

@[simp] theorem pcmLaxMinus_apply (z : 𝕜) (jMinus : 𝔤) :
    pcmLaxMinus z jMinus = (1 + z)⁻¹ • jMinus := by rfl

/-- Clearing the spectral denominator $(1 - z^2)$ expresses the curvature of the PCM Lax
connection as a linear polynomial in $z$ whose constant term is Maurer–Cartan curvature and whose
linear term is current conservation. -/
theorem pcmLax_mcZeroCurvature_mul {z : 𝕜} (hz1 : z ≠ 1) (hz2 : z ≠ -1)
    (djPlus_minus djMinus_plus jPlus jMinus : 𝔤) :
    (1 - z ^ 2) • mcZeroCurvature ((1 + z)⁻¹ • djPlus_minus) ((1 - z)⁻¹ • djMinus_plus)
        (pcmLaxPlus z jPlus) (pcmLaxMinus z jMinus) =
      mcZeroCurvature djPlus_minus djMinus_plus jPlus jMinus -
        z • (djPlus_minus + djMinus_plus) := by
  have h1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h2 : 1 + z ≠ 0 := fun h ↦ hz2 (eq_neg_of_add_eq_zero_right h)
  have hf : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
  have hc1 : (1 - z ^ 2) * (1 + z)⁻¹ = 1 - z := by rw [hf, mul_assoc, mul_inv_cancel₀ h2, mul_one]
  have hc2 : (1 - z ^ 2) * (1 - z)⁻¹ = 1 + z := by
    rw [hf, mul_comm (1 - z), mul_assoc, mul_inv_cancel₀ h1, mul_one]
  have hc3 : (1 - z ^ 2) * ((1 - z)⁻¹ * (1 + z)⁻¹) = 1 := by
    rw [hf, mul_mul_mul_comm, mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, one_mul]
  simp only [mcZeroCurvature_apply, pcmLaxPlus_apply, pcmLaxMinus_apply, smul_lie, lie_smul,
    smul_add, smul_sub, smul_smul, hc1, hc2, mul_comm (1 + z)⁻¹ (1 - z)⁻¹, hc3, one_smul]
  rw [sub_smul, add_smul, one_smul, one_smul]; abel

/-- **PCM Lax integrability**: over a field of characteristic zero, the PCM Lax connection is
flat for all spectral parameters $z \neq \pm 1$ if and only if $(j_+, j_-)$ is both conserved and
Maurer–Cartan flat. -/
theorem pcmLax_flat_iff [CharZero 𝕜] (djPlus_minus djMinus_plus jPlus jMinus : 𝔤) :
    (∀ z : 𝕜, z ≠ 1 → z ≠ -1 →
      mcZeroCurvature ((1 + z)⁻¹ • djPlus_minus) ((1 - z)⁻¹ • djMinus_plus)
        (pcmLaxPlus z jPlus) (pcmLaxMinus z jMinus) = 0) ↔
      IsLightConeConserved djPlus_minus djMinus_plus ∧
        IsMaurerCartanFlat djPlus_minus djMinus_plus jPlus jMinus := by
  constructor
  · intro h
    have hz0 := (pcmLax_mcZeroCurvature_mul (z := (0 : 𝕜)) (by norm_num) (by norm_num)
      djPlus_minus djMinus_plus jPlus jMinus).symm
    rw [h 0 (by norm_num) (by norm_num), smul_zero, zero_smul, sub_zero] at hz0
    have hz2 := (pcmLax_mcZeroCurvature_mul (z := (2 : 𝕜)) (by norm_num) (by norm_num)
      djPlus_minus djMinus_plus jPlus jMinus).symm
    rw [h 2 (by norm_num) (by norm_num), smul_zero, hz0, zero_sub, neg_eq_zero,
      smul_eq_zero] at hz2
    exact ⟨hz2.resolve_left (by norm_num), hz0⟩
  · rintro ⟨hcons, hflat⟩ z hz1 hz2
    have h1z2 : 1 - z ^ 2 ≠ 0 := by
      have hf : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
      rw [hf]
      exact mul_ne_zero (sub_ne_zero.mpr hz1.symm) fun h ↦ hz2 (eq_neg_of_add_eq_zero_right h)
    have hm := pcmLax_mcZeroCurvature_mul hz1 hz2 djPlus_minus djMinus_plus jPlus jMinus
    rw [(isMaurerCartanFlat_def _ _ _ _).mp hflat, (isLightConeConserved_def _ _).mp hcons,
      smul_zero, sub_zero] at hm
    exact (smul_eq_zero.mp hm).resolve_left h1z2

/-- First Euclidean world-sheet component $L_1(z) = \frac{j_1 - z j_2}{1 + z^2}$ of the PCM Lax
connection $L(z) = \frac{j + z \star j}{1 + z^2}$ (eq. (2.6)). -/
def pcmEuclidLax1 (z : 𝕜) (j1 j2 : 𝔤) : 𝔤 := (1 + z ^ 2)⁻¹ • (j1 - z • j2)

theorem pcmEuclidLax1_def (z : 𝕜) :
    pcmEuclidLax1 (𝔤 := 𝔤) z = fun j1 j2 ↦ (1 + z ^ 2)⁻¹ • (j1 - z • j2) := by rfl

@[simp] theorem pcmEuclidLax1_apply (z : 𝕜) (j1 j2 : 𝔤) :
    pcmEuclidLax1 z j1 j2 = (1 + z ^ 2)⁻¹ • (j1 - z • j2) := by rfl

/-- Second Euclidean world-sheet component $L_2(z) = \frac{j_2 + z j_1}{1 + z^2}$ of the PCM Lax
connection $L(z) = \frac{j + z \star j}{1 + z^2}$ (eq. (2.6)). -/
def pcmEuclidLax2 (z : 𝕜) (j1 j2 : 𝔤) : 𝔤 := (1 + z ^ 2)⁻¹ • (j2 + z • j1)

theorem pcmEuclidLax2_def (z : 𝕜) :
    pcmEuclidLax2 (𝔤 := 𝔤) z = fun j1 j2 ↦ (1 + z ^ 2)⁻¹ • (j2 + z • j1) := by rfl

@[simp] theorem pcmEuclidLax2_apply (z : 𝕜) (j1 j2 : 𝔤) :
    pcmEuclidLax2 z j1 j2 = (1 + z ^ 2)⁻¹ • (j2 + z • j1) := by rfl

/-- Exact Euclidean zero-curvature identity for $L(z) = \frac{j + z \star j}{1 + z^2}$ when
$1 + z^2 \neq 0$. -/
theorem pcmEuclidLax_mcZeroCurvature_eq {z : 𝕜} (hz : 1 + z ^ 2 ≠ 0)
    (dj12 dj21 dj11 dj22 j1 j2 : 𝔤) :
    mcZeroCurvature ((1 + z ^ 2)⁻¹ • (dj12 + z • dj11)) ((1 + z ^ 2)⁻¹ • (dj21 - z • dj22))
        (pcmEuclidLax1 z j1 j2) (pcmEuclidLax2 z j1 j2) =
      (1 + z ^ 2)⁻¹ • (mcZeroCurvature dj12 dj21 j1 j2 + z • (dj11 + dj22)) := by
  have hlie : ⁅(1 + z ^ 2)⁻¹ • (j1 - z • j2), (1 + z ^ 2)⁻¹ • (j2 + z • j1)⁆ =
      (1 + z ^ 2)⁻¹ • ⁅j1, j2⁆ := by
    rw [smul_lie, lie_smul, smul_smul]
    have hbr : ⁅j1 - z • j2, j2 + z • j1⁆ = (1 + z ^ 2) • ⁅j1, j2⁆ := by
      simp only [sub_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_sub]
      rw [← lie_skew j1 j2]; module
    rw [hbr, smul_smul, mul_assoc, inv_mul_cancel₀ hz, mul_one]
  rw [mcZeroCurvature_apply, pcmEuclidLax1_apply, pcmEuclidLax2_apply, hlie,
    mcZeroCurvature_apply]
  module

/-- **Euclidean PCM Lax integrability** (eq. (2.7)): over a field of characteristic zero, the
Euclidean Lax connection $L(z) = \frac{j + z \star j}{1 + z^2}$ is flat for all $z$ with
$1 + z^2 \neq 0$ if and only if $d \star j = 0$ (`dj11 + dj22 = 0`) and $dj + \frac{1}{2}[j
\wedge j] = 0$. -/
theorem pcmEuclidLax_flat_iff [CharZero 𝕜] (dj12 dj21 dj11 dj22 j1 j2 : 𝔤) :
    (∀ z : 𝕜, 1 + z ^ 2 ≠ 0 →
      mcZeroCurvature ((1 + z ^ 2)⁻¹ • (dj12 + z • dj11)) ((1 + z ^ 2)⁻¹ • (dj21 - z • dj22))
        (pcmEuclidLax1 z j1 j2) (pcmEuclidLax2 z j1 j2) = 0) ↔
      dj11 + dj22 = 0 ∧ IsMaurerCartanFlat dj12 dj21 j1 j2 := by
  constructor
  · intro h
    have hz0 := (pcmEuclidLax_mcZeroCurvature_eq (z := (0 : 𝕜)) (by norm_num)
      dj12 dj21 dj11 dj22 j1 j2).symm.trans (h 0 (by norm_num))
    simp only [zero_pow two_ne_zero, add_zero, inv_one, one_smul, zero_smul] at hz0
    have hz1 := (pcmEuclidLax_mcZeroCurvature_eq (z := (1 : 𝕜)) (by norm_num)
      dj12 dj21 dj11 dj22 j1 j2).symm.trans (h 1 (by norm_num))
    rw [hz0, zero_add, one_smul, smul_eq_zero] at hz1
    have hdiv : (1 + (1 : 𝕜) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (by norm_num)
    exact ⟨hz1.resolve_left hdiv, hz0⟩
  · rintro ⟨hcons, hflat⟩ z hz
    rw [pcmEuclidLax_mcZeroCurvature_eq hz, (isMaurerCartanFlat_def _ _ _ _).mp hflat,
      hcons, smul_zero, add_zero, smul_zero]

end PCMLaxField

/-! ## 2. PCM Einstein Killing–Ricci Identity and 1-Loop RG Flow -/

section PCMEinsteinRG

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- Running squared coupling $\lambda^2(t) = (-h^\vee t)^{-1}$ of the 1-loop PCM RG flow. -/
noncomputable def pcmRunningCouplingSq (hDual t : ℝ) : ℝ := (-hDual * t)⁻¹

theorem pcmRunningCouplingSq_def : pcmRunningCouplingSq = fun hDual t : ℝ ↦ (-hDual * t)⁻¹ := by
  rfl

@[simp] theorem pcmRunningCouplingSq_apply (hDual t : ℝ) :
    pcmRunningCouplingSq hDual t = (-hDual * t)⁻¹ := by rfl

/-- Inverse squared PCM coupling $\lambda^{-2}(t) = -h^\vee t$. -/
theorem inv_pcmRunningCouplingSq (hDual t : ℝ) :
    (pcmRunningCouplingSq hDual t)⁻¹ = -hDual * t := by
  rw [pcmRunningCouplingSq_apply, inv_inv]

/-- 1-loop PCM Ricci flow ODE $-\frac{d}{dt}(\lambda^{-2}(t)) = h^\vee$ along
$\lambda^2(t) = (-h^\vee t)^{-1}$. -/
theorem neg_deriv_inv_pcmRunningCouplingSq (hDual t : ℝ) :
    -deriv (fun s ↦ (pcmRunningCouplingSq hDual s)⁻¹) t = hDual := by
  have h : (fun s ↦ (pcmRunningCouplingSq hDual s)⁻¹) = fun s ↦ -hDual * s :=
    funext fun s ↦ inv_pcmRunningCouplingSq hDual s
  have hd : HasDerivAt (fun s : ℝ ↦ -hDual * s) (-hDual * 1) t :=
    (hasDerivAt_id t).const_mul (-hDual)
  rw [h, hd.deriv, mul_one, neg_neg]

/-- Positivity of $\lambda^2(t)$ in the ultraviolet regime $t < 0$ for $h^\vee > 0$. -/
theorem pcmRunningCouplingSq_pos {hDual t : ℝ} (hh : 0 < hDual) (ht : t < 0) :
    0 < pcmRunningCouplingSq hDual t := by
  rw [pcmRunningCouplingSq_apply, inv_pos]; nlinarith

/-- Ultraviolet asymptotic freedom of the PCM: $\lambda^2(t) \to 0$ as $t \to -\infty$ when
$h^\vee > 0$. -/
theorem tendsto_pcmRunningCouplingSq_atBot {hDual : ℝ} (hh : 0 < hDual) :
    Filter.Tendsto (pcmRunningCouplingSq hDual) Filter.atBot (nhds 0) := by
  have hlin : Filter.Tendsto (fun t : ℝ ↦ -hDual * t) Filter.atBot Filter.atTop := by
    have hfun : (fun t : ℝ ↦ -hDual * t) = fun x : ℝ ↦ hDual * -x := funext fun x ↦ by ring
    rw [hfun]; exact Filter.Tendsto.const_mul_atTop hh Filter.tendsto_neg_atBot_atTop
  exact tendsto_inv_atTop_zero.comp hlin

/-- **Einstein Killing–Ricci identity at the identity of a Lie group**: for an
$\mathrm{ad}$-invariant left-invariant Riemannian metric induced by $-\lambda^{-2} \Phi$ where the
adjoint representation has invariant-form ratio $4 h^\vee$ relative to $\Phi$
($\kappa_{\mathfrak{g}} = 4 h^\vee \Phi$), the Levi-Civita Ricci tensor satisfies
$\mathrm{Ric}_1 = (h^\vee \lambda^2) \langle \cdot, \cdot \rangle_1$ (and
$\mathrm{Ric}_1 = h^\vee G$ at unit scale $\lambda^2 = 1$). -/
theorem pcm_ricciTensor_one_einstein
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [T2Space G] [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
    [IsContMDiffRiemannianBundle I 1 E (fun g : G ↦ TangentSpace I g)]
    {cov : CovariantDerivative I E (fun g : G ↦ TangentSpace I g)}
    [cov.ContMDiffCovariantDerivative ∞] (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (had : BilinForm.lieInvariant (TangentSpace I (1 : G)) (innerₗ (TangentSpace I (1 : G))))
    {Φ : BilinForm ℝ (TangentSpace I (1 : G))} {hDual lamSq : ℝ} (hlam : lamSq ≠ 0)
    (hRatio : (LieAlgebra.ad ℝ (TangentSpace I (1 : G))).HasFormRatio Φ
      (BilinForm.endTraceForm ℝ (TangentSpace I (1 : G))) (4 * hDual))
    (hMetric : ∀ a b : TangentSpace I (1 : G), inner ℝ a b = -lamSq⁻¹ * Φ a b)
    (a b : TangentSpace I (1 : G)) :
    cov.ricciTensor 1 a b = hDual * lamSq * inner ℝ a b := by
  have hKill : killingForm ℝ (TangentSpace I (1 : G)) = (4 * hDual) • Φ :=
    (LieAlgebra.hasFormRatio_ad_endTraceForm_iff Φ (4 * hDual)).mp hRatio
  rw [hcov.ricciTensor_one hL had a b, hKill, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, hMetric a b]
  field_simp

/-- Global left-invariant extension of the PCM Einstein identity $\mathrm{Ric}_g = h^\vee G_g$ at
unit normalization $\lambda^2 = 1$ for every $g \in G$ and $u, v \in T_g G$. -/
theorem pcm_ricciTensor_einstein_global
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [T2Space G] [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
    [IsContMDiffRiemannianBundle I 1 E (fun g : G ↦ TangentSpace I g)]
    {cov : CovariantDerivative I E (fun g : G ↦ TangentSpace I g)}
    [cov.ContMDiffCovariantDerivative ∞] (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (had : BilinForm.lieInvariant (TangentSpace I (1 : G)) (innerₗ (TangentSpace I (1 : G))))
    {Φ : BilinForm ℝ (TangentSpace I (1 : G))} {hDual : ℝ}
    (hRatio : (LieAlgebra.ad ℝ (TangentSpace I (1 : G))).HasFormRatio Φ
      (BilinForm.endTraceForm ℝ (TangentSpace I (1 : G))) (4 * hDual))
    (hMetric : ∀ a b : TangentSpace I (1 : G), inner ℝ a b = -Φ a b)
    (g : G) (u v : TangentSpace I g) :
    cov.ricciTensor g u v = hDual * inner ℝ u v := by
  obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  obtain ⟨b, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  have hKill : killingForm ℝ (TangentSpace I (1 : G)) = (4 * hDual) • Φ :=
    (LieAlgebra.hasFormRatio_ad_endTraceForm_iff Φ (4 * hDual)).mp hRatio
  rw [hcov.ricciTensor_mulInvariantVectorField hL had a b g, hL g a b, hKill,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, hMetric a b]
  ring

end PCMEinsteinRG

/-! ## 3. Symmetric Space $G/H$ Sigma Model Lax Integrability -/

section SymmetricSpaceLax

variable {𝕜 𝔤 : Type*} [Field 𝕜] [LieRing 𝔤] [LieAlgebra 𝕜 𝔤]

/-- Decomposition of any current $j \in \mathfrak{g}$ into its fixed ($\mathfrak{h}$) and
anti-fixed ($\mathfrak{m}$) components under an involutive Lie automorphism $\sigma$. -/
theorem symmCurrent_decomp [CharZero 𝕜] {σ : 𝔤 ≃ₗ⁅𝕜⁆ 𝔤} (hσ : σ.IsInvolutive) (j : 𝔤) :
    let h2 : IsUnit (2 : 𝕜) := Ne.isUnit (by norm_num)
    σ.fixedProj h2 j ∈ σ.toLieHom.fixedSubalgebra ∧
      σ.antiFixedProj h2 j ∈ σ.antiFixedSubmodule ∧
      σ.fixedProj h2 j + σ.antiFixedProj h2 j = j := by
  intro h2
  exact ⟨hσ.fixedProj_mem h2 j, hσ.antiFixedProj_mem h2 j,
    σ.fixedProj_apply_add_antiFixedProj_apply h2 j⟩

/-- First Euclidean world-sheet component
$L_1(z) = A_1 + \frac{1 - z^2}{1 + z^2} K_1 - \frac{2 z}{1 + z^2} K_2$ of the symmetric-space
Lax connection $L(z) = A + \frac{1 - z^2}{1 + z^2} K + \frac{2 z}{1 + z^2} \star K$. -/
def symmEuclidLax1 (z : 𝕜) (A1 K1 K2 : 𝔤) : 𝔤 :=
  A1 + ((1 - z ^ 2) / (1 + z ^ 2)) • K1 - ((2 * z) / (1 + z ^ 2)) • K2

theorem symmEuclidLax1_def (z : 𝕜) : symmEuclidLax1 (𝔤 := 𝔤) z = fun A1 K1 K2 ↦
    A1 + ((1 - z ^ 2) / (1 + z ^ 2)) • K1 - ((2 * z) / (1 + z ^ 2)) • K2 := by rfl

@[simp] theorem symmEuclidLax1_apply (z : 𝕜) (A1 K1 K2 : 𝔤) : symmEuclidLax1 z A1 K1 K2 =
    A1 + ((1 - z ^ 2) / (1 + z ^ 2)) • K1 - ((2 * z) / (1 + z ^ 2)) • K2 := by rfl

/-- Second Euclidean world-sheet component
$L_2(z) = A_2 + \frac{1 - z^2}{1 + z^2} K_2 + \frac{2 z}{1 + z^2} K_1$ of the symmetric-space
Lax connection. -/
def symmEuclidLax2 (z : 𝕜) (A2 K1 K2 : 𝔤) : 𝔤 :=
  A2 + ((1 - z ^ 2) / (1 + z ^ 2)) • K2 + ((2 * z) / (1 + z ^ 2)) • K1

theorem symmEuclidLax2_def (z : 𝕜) : symmEuclidLax2 (𝔤 := 𝔤) z = fun A2 K1 K2 ↦
    A2 + ((1 - z ^ 2) / (1 + z ^ 2)) • K2 + ((2 * z) / (1 + z ^ 2)) • K1 := by rfl

@[simp] theorem symmEuclidLax2_apply (z : 𝕜) (A2 K1 K2 : 𝔤) : symmEuclidLax2 z A2 K1 K2 =
    A2 + ((1 - z ^ 2) / (1 + z ^ 2)) • K2 + ((2 * z) / (1 + z ^ 2)) • K1 := by rfl

/-- Positive light-cone component $L_+(z) = A_+ + \frac{1 + z}{1 - z} K_+$ of the symmetric-space
Lax connection. -/
def symmLaxPlus (z : 𝕜) (APlus KPlus : 𝔤) : 𝔤 := APlus + ((1 + z) / (1 - z)) • KPlus

theorem symmLaxPlus_def (z : 𝕜) :
    symmLaxPlus (𝔤 := 𝔤) z = fun APlus KPlus ↦ APlus + ((1 + z) / (1 - z)) • KPlus := by rfl

@[simp] theorem symmLaxPlus_apply (z : 𝕜) (APlus KPlus : 𝔤) :
    symmLaxPlus z APlus KPlus = APlus + ((1 + z) / (1 - z)) • KPlus := by rfl

/-- Negative light-cone component $L_-(z) = A_- + \frac{1 - z}{1 + z} K_-$ of the symmetric-space
Lax connection. -/
def symmLaxMinus (z : 𝕜) (AMinus KMinus : 𝔤) : 𝔤 := AMinus + ((1 - z) / (1 + z)) • KMinus

theorem symmLaxMinus_def (z : 𝕜) :
    symmLaxMinus (𝔤 := 𝔤) z = fun AMinus KMinus ↦ AMinus + ((1 - z) / (1 + z)) • KMinus := by rfl

@[simp] theorem symmLaxMinus_apply (z : 𝕜) (AMinus KMinus : 𝔤) :
    symmLaxMinus z AMinus KMinus = AMinus + ((1 - z) / (1 + z)) • KMinus := by rfl

/-- Exact $\mathfrak{h} \oplus \mathfrak{m}$ decomposition of the curvature of the Euclidean
symmetric-space Lax connection for all $z$ with $1 + z^2 \neq 0$, using the rational circle
identity $\left(\frac{1 - z^2}{1 + z^2}\right)^2 + \left(\frac{2 z}{1 + z^2}\right)^2 = 1$. -/
theorem symmEuclidLax_curvature_eq {z : 𝕜} (hz : 1 + z ^ 2 ≠ 0)
    (dA12 dA21 dK12 dK21 dK11 dK22 A1 A2 K1 K2 : 𝔤) :
    mcZeroCurvature
        (dA12 + ((1 - z ^ 2) / (1 + z ^ 2)) • dK12 + ((2 * z) / (1 + z ^ 2)) • dK11)
        (dA21 + ((1 - z ^ 2) / (1 + z ^ 2)) • dK21 - ((2 * z) / (1 + z ^ 2)) • dK22)
        (symmEuclidLax1 z A1 K1 K2) (symmEuclidLax2 z A2 K1 K2) =
      (dA12 - dA21 + ⁅A1, A2⁆ + ⁅K1, K2⁆) +
        ((1 - z ^ 2) / (1 + z ^ 2)) • (dK12 - dK21 + ⁅A1, K2⁆ - ⁅A2, K1⁆) +
        ((2 * z) / (1 + z ^ 2)) • (dK11 + dK22 + ⁅A1, K1⁆ + ⁅A2, K2⁆) := by
  set α : 𝕜 := (1 - z ^ 2) / (1 + z ^ 2)
  set β : 𝕜 := (2 * z) / (1 + z ^ 2)
  have hpyth : α * α + β * β = 1 := by dsimp [α, β]; field_simp; ring
  rw [mcZeroCurvature_apply, symmEuclidLax1_apply, symmEuclidLax2_apply]
  change (dA12 + α • dK12 + β • dK11) - (dA21 + α • dK21 - β • dK22) +
      ⁅A1 + α • K1 - β • K2, A2 + α • K2 + β • K1⁆ =
    (dA12 - dA21 + ⁅A1, A2⁆ + ⁅K1, K2⁆) + α • (dK12 - dK21 + ⁅A1, K2⁆ - ⁅A2, K1⁆) +
      β • (dK11 + dK22 + ⁅A1, K1⁆ + ⁅A2, K2⁆)
  simp only [add_lie, sub_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero,
    sub_zero]
  rw [← lie_skew K2 K1, ← lie_skew A2 K1, ← lie_skew A2 K2]
  have hK : ⁅K1, K2⁆ = (α * α) • ⁅K1, K2⁆ + (β * β) • ⁅K1, K2⁆ := by
    rw [← add_smul, hpyth, one_smul]
  conv_rhs => rw [hK]
  module

/-- **Euclidean symmetric-space $G/H$ Lax integrability**: for an involutive Lie automorphism
$\sigma$ over a field of characteristic zero, the Euclidean Lax connection
`(symmEuclidLax1 z, symmEuclidLax2 z)` is flat for all $z$ with $1 + z^2 \neq 0$ if and only if
the $\mathfrak{h}$-curvature equation, the $\mathfrak{m}$-covariant flatness equation, and the
$\mathfrak{m}$-covariant conservation equation all hold. -/
theorem symmLax_flat_iff [CharZero 𝕜] {σ : 𝔤 ≃ₗ⁅𝕜⁆ 𝔤} (hσ : σ.IsInvolutive)
    {dA12 dA21 dK12 dK21 dK11 dK22 A1 A2 K1 K2 : 𝔤}
    (hdA12 : dA12 ∈ σ.toLieHom.fixedSubalgebra) (hdA21 : dA21 ∈ σ.toLieHom.fixedSubalgebra)
    (hA1 : A1 ∈ σ.toLieHom.fixedSubalgebra) (hA2 : A2 ∈ σ.toLieHom.fixedSubalgebra)
    (hdK12 : dK12 ∈ σ.antiFixedSubmodule) (hdK21 : dK21 ∈ σ.antiFixedSubmodule)
    (hK1 : K1 ∈ σ.antiFixedSubmodule) (hK2 : K2 ∈ σ.antiFixedSubmodule) :
    (∀ z : 𝕜, 1 + z ^ 2 ≠ 0 →
      mcZeroCurvature (dA12 + ((1 - z ^ 2) / (1 + z ^ 2)) • dK12 + ((2 * z) / (1 + z ^ 2)) • dK11)
        (dA21 + ((1 - z ^ 2) / (1 + z ^ 2)) • dK21 - ((2 * z) / (1 + z ^ 2)) • dK22)
        (symmEuclidLax1 z A1 K1 K2) (symmEuclidLax2 z A2 K1 K2) = 0) ↔
      dA12 - dA21 + ⁅A1, A2⁆ + ⁅K1, K2⁆ = 0 ∧
        dK12 - dK21 + ⁅A1, K2⁆ - ⁅A2, K1⁆ = 0 ∧
        dK11 + dK22 + ⁅A1, K1⁆ + ⁅A2, K2⁆ = 0 := by
  have h2 : IsUnit (2 : 𝕜) := Ne.isUnit (by norm_num)
  have hsymm := hσ.isSymmetricDecomposition h2
  have hdisj := Submodule.disjoint_def.mp (σ.disjoint_fixedSubalgebra_antiFixedSubmodule h2)
  have hH_mem : dA12 - dA21 + ⁅A1, A2⁆ + ⁅K1, K2⁆ ∈ σ.toLieHom.fixedSubalgebra.toSubmodule :=
    add_mem (add_mem (sub_mem hdA12 hdA21) (σ.toLieHom.fixedSubalgebra.lie_mem hA1 hA2))
      (hsymm.lie_mem_left hK1 hK2)
  have hM1_mem : dK12 - dK21 + ⁅A1, K2⁆ - ⁅A2, K1⁆ ∈ σ.antiFixedSubmodule :=
    sub_mem (add_mem (sub_mem hdK12 hdK21) (hsymm.lie_mem_right hA1 hK2))
      (hsymm.lie_mem_right hA2 hK1)
  constructor
  · intro h
    have hz0 := (symmEuclidLax_curvature_eq (z := (0 : 𝕜)) (by norm_num)
      dA12 dA21 dK12 dK21 dK11 dK22 A1 A2 K1 K2).symm.trans (h 0 (by norm_num))
    simp only [zero_pow two_ne_zero, sub_zero, add_zero, div_one, one_smul, mul_zero,
      zero_smul] at hz0
    have hH0 : dA12 - dA21 + ⁅A1, A2⁆ + ⁅K1, K2⁆ = 0 :=
      hdisj _ hH_mem ((eq_neg_of_add_eq_zero_left hz0).symm ▸ neg_mem hM1_mem)
    have hM10 : dK12 - dK21 + ⁅A1, K2⁆ - ⁅A2, K1⁆ = 0 := by rw [hH0, zero_add] at hz0; exact hz0
    have hz1 := (symmEuclidLax_curvature_eq (z := (1 : 𝕜)) (by norm_num)
      dA12 dA21 dK12 dK21 dK11 dK22 A1 A2 K1 K2).symm.trans (h 1 (by norm_num))
    rw [hH0, hM10, smul_zero, zero_add, zero_add,
      show ((2 * (1 : 𝕜)) / (1 + (1 : 𝕜) ^ 2)) = 1 by norm_num, one_smul] at hz1
    exact ⟨hH0, hM10, hz1⟩
  · rintro ⟨hH0, hM10, hM20⟩ z hz
    rw [symmEuclidLax_curvature_eq hz, hH0, hM10, hM20, smul_zero, smul_zero, add_zero, add_zero]

/-- **Light-cone symmetric-space $G/H$ Lax integrability**: over a field of characteristic zero,
the light-cone Lax pair `(symmLaxPlus z, symmLaxMinus z)` has zero curvature for all $z \neq \pm 1$
if and only if the $\mathfrak{h}$-curvature equation and both light-cone covariant conservation /
flatness equations $D_+ K_- = 0$ and $D_- K_+ = 0$ hold. -/
theorem symmLax_lightCone_flat_iff [CharZero 𝕜] {σ : 𝔤 ≃ₗ⁅𝕜⁆ 𝔤} (hσ : σ.IsInvolutive)
    {dAPlusMinus dAMinusPlus dKPlusMinus dKMinusPlus APlus AMinus KPlus KMinus : 𝔤}
    (hdA1 : dAPlusMinus ∈ σ.toLieHom.fixedSubalgebra)
    (hdA2 : dAMinusPlus ∈ σ.toLieHom.fixedSubalgebra)
    (hA1 : APlus ∈ σ.toLieHom.fixedSubalgebra) (hA2 : AMinus ∈ σ.toLieHom.fixedSubalgebra)
    (hdK1 : dKPlusMinus ∈ σ.antiFixedSubmodule) (hdK2 : dKMinusPlus ∈ σ.antiFixedSubmodule)
    (hK1 : KPlus ∈ σ.antiFixedSubmodule) (hK2 : KMinus ∈ σ.antiFixedSubmodule) :
    (∀ z : 𝕜, z ≠ 1 → z ≠ -1 →
      mcZeroCurvature (dAPlusMinus + ((1 - z) / (1 + z)) • dKPlusMinus)
        (dAMinusPlus + ((1 + z) / (1 - z)) • dKMinusPlus)
        (symmLaxPlus z APlus KPlus) (symmLaxMinus z AMinus KMinus) = 0) ↔
      dAPlusMinus - dAMinusPlus + ⁅APlus, AMinus⁆ + ⁅KPlus, KMinus⁆ = 0 ∧
        dKPlusMinus + ⁅APlus, KMinus⁆ = 0 ∧
        dKMinusPlus + ⁅AMinus, KPlus⁆ = 0 := by
  have h2 : IsUnit (2 : 𝕜) := Ne.isUnit (by norm_num)
  have hsymm := hσ.isSymmetricDecomposition h2
  have hdisj := Submodule.disjoint_def.mp (σ.disjoint_fixedSubalgebra_antiFixedSubmodule h2)
  have hexpand : ∀ {z : 𝕜}, z ≠ 1 → z ≠ -1 →
      mcZeroCurvature (dAPlusMinus + ((1 - z) / (1 + z)) • dKPlusMinus)
        (dAMinusPlus + ((1 + z) / (1 - z)) • dKMinusPlus)
        (symmLaxPlus z APlus KPlus) (symmLaxMinus z AMinus KMinus) =
      (dAPlusMinus - dAMinusPlus + ⁅APlus, AMinus⁆ + ⁅KPlus, KMinus⁆) +
        (((1 - z) / (1 + z)) • (dKPlusMinus + ⁅APlus, KMinus⁆) -
          ((1 + z) / (1 - z)) • (dKMinusPlus + ⁅AMinus, KPlus⁆)) := by
    intro z hz1 hz2
    have h1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have h1' : 1 + z ≠ 0 := fun h ↦ hz2 (eq_neg_of_add_eq_zero_right h)
    have hK : ⁅((1 + z) / (1 - z)) • KPlus, ((1 - z) / (1 + z)) • KMinus⁆ = ⁅KPlus, KMinus⁆ := by
      have hprod : ((1 + z) / (1 - z)) * ((1 - z) / (1 + z)) = 1 := by field_simp
      rw [smul_lie, lie_smul, smul_smul, hprod, one_smul]
    rw [mcZeroCurvature_apply, symmLaxPlus_apply, symmLaxMinus_apply]
    simp only [add_lie, lie_add]
    rw [hK, smul_lie, lie_smul, ← lie_skew AMinus KPlus]; module
  have hH_mem : dAPlusMinus - dAMinusPlus + ⁅APlus, AMinus⁆ + ⁅KPlus, KMinus⁆ ∈
      σ.toLieHom.fixedSubalgebra.toSubmodule :=
    add_mem (add_mem (sub_mem hdA1 hdA2) (σ.toLieHom.fixedSubalgebra.lie_mem hA1 hA2))
      (hsymm.lie_mem_left hK1 hK2)
  have hM1_mem : dKPlusMinus + ⁅APlus, KMinus⁆ ∈ σ.antiFixedSubmodule :=
    add_mem hdK1 (hsymm.lie_mem_right hA1 hK2)
  have hM2_mem : dKMinusPlus + ⁅AMinus, KPlus⁆ ∈ σ.antiFixedSubmodule :=
    add_mem hdK2 (hsymm.lie_mem_right hA2 hK1)
  constructor
  · intro h
    have split_z : ∀ {z : 𝕜}, z ≠ 1 → z ≠ -1 →
        dAPlusMinus - dAMinusPlus + ⁅APlus, AMinus⁆ + ⁅KPlus, KMinus⁆ = 0 ∧
          ((1 - z) / (1 + z)) • (dKPlusMinus + ⁅APlus, KMinus⁆) -
            ((1 + z) / (1 - z)) • (dKMinusPlus + ⁅AMinus, KPlus⁆) = 0 := by
      intro z hz1 hz2
      have hz_eq := (hexpand hz1 hz2).symm.trans (h z hz1 hz2)
      have hM_mem := sub_mem (σ.antiFixedSubmodule.smul_mem ((1 - z) / (1 + z)) hM1_mem)
        (σ.antiFixedSubmodule.smul_mem ((1 + z) / (1 - z)) hM2_mem)
      have hH0 : dAPlusMinus - dAMinusPlus + ⁅APlus, AMinus⁆ + ⁅KPlus, KMinus⁆ = 0 :=
        hdisj _ hH_mem ((eq_neg_of_add_eq_zero_left hz_eq).symm ▸ neg_mem hM_mem)
      rw [hH0, zero_add] at hz_eq; exact ⟨hH0, hz_eq⟩
    obtain ⟨hH0, hM_z0⟩ := split_z (z := (0 : 𝕜)) (by norm_num) (by norm_num)
    obtain ⟨_, hM_z2⟩ := split_z (z := (2 : 𝕜)) (by norm_num) (by norm_num)
    simp only [sub_zero, add_zero, div_one, one_smul, sub_eq_zero] at hM_z0
    rw [hM_z0, ← sub_smul, smul_eq_zero] at hM_z2
    have hD2 : dKMinusPlus + ⁅AMinus, KPlus⁆ = 0 := hM_z2.resolve_left (by norm_num)
    exact ⟨hH0, hM_z0.trans hD2, hD2⟩
  · rintro ⟨hH0, hD1, hD2⟩ z hz1 hz2
    rw [hexpand hz1 hz2, hH0, hD1, hD2, smul_zero, smul_zero, sub_self, add_zero]

/-- **Symmetric $G/H$ auxiliary gauge splitting** (eq. (2.12)): for any $\sigma$-invariant bilinear
form $\kappa$ on $\mathfrak{g} = \mathfrak{h} \oplus \mathfrak{m}$, shifting $(j_+, j_-)$ by
gauge fields $A_+, A_- \in \mathfrak{h}$ decouples cleanly into $\mathfrak{m}$ and
$\mathfrak{h}$ pairings. -/
theorem symmAction_gauge_splitting [CharZero 𝕜] {σ : 𝔤 ≃ₗ⁅𝕜⁆ 𝔤} (hσ : σ.IsInvolutive)
    {κ : BilinForm 𝕜 𝔤} (hκσ : ∀ x y : 𝔤, κ (σ x) (σ y) = κ x y)
    (jPlus jMinus : 𝔤) {APlus AMinus : 𝔤}
    (hAP : APlus ∈ σ.toLieHom.fixedSubalgebra) (hAM : AMinus ∈ σ.toLieHom.fixedSubalgebra) :
    let h2 : IsUnit (2 : 𝕜) := Ne.isUnit (by norm_num)
    κ (jPlus + APlus) (jMinus + AMinus) =
      κ (σ.antiFixedProj h2 jPlus) (σ.antiFixedProj h2 jMinus) +
        κ (σ.fixedProj h2 jPlus + APlus) (σ.fixedProj h2 jMinus + AMinus) := by
  intro h2
  have hp : jPlus + APlus = σ.antiFixedProj h2 jPlus + (σ.fixedProj h2 jPlus + APlus) :=
    (congrArg (· + APlus) (σ.fixedProj_apply_add_antiFixedProj_apply h2 jPlus)).symm.trans
      (by abel)
  have hm : jMinus + AMinus = σ.antiFixedProj h2 jMinus + (σ.fixedProj h2 jMinus + AMinus) :=
    (congrArg (· + AMinus) (σ.fixedProj_apply_add_antiFixedProj_apply h2 jMinus)).symm.trans
      (by abel)
  have h01 : κ (σ.antiFixedProj h2 jPlus) (σ.fixedProj h2 jMinus + AMinus) = 0 :=
    σ.bilinForm_apply_eq_zero_of_mem_antiFixedSubmodule_of_mem_fixedSubalgebra h2 hκσ
      (hσ.antiFixedProj_mem h2 jPlus) (add_mem (hσ.fixedProj_mem h2 jMinus) hAM)
  have h02 : κ (σ.fixedProj h2 jPlus + APlus) (σ.antiFixedProj h2 jMinus) = 0 :=
    σ.bilinForm_apply_eq_zero_of_mem_fixedSubalgebra_of_mem_antiFixedSubmodule h2 hκσ
      (add_mem (hσ.fixedProj_mem h2 jPlus) hAP) (hσ.antiFixedProj_mem h2 jMinus)
  have hL1 : κ (σ.antiFixedProj h2 jPlus) (jMinus + AMinus) =
      κ (σ.antiFixedProj h2 jPlus) (σ.antiFixedProj h2 jMinus) := by
    rw [hm, BilinForm.add_right, h01, add_zero]
  have hL2 : κ (σ.fixedProj h2 jPlus + APlus) (jMinus + AMinus) =
      κ (σ.fixedProj h2 jPlus + APlus) (σ.fixedProj h2 jMinus + AMinus) := by
    rw [hm, BilinForm.add_right, h02, zero_add]
  rw [hp, BilinForm.add_left, hL1, hL2]

/-- **Symmetric $G/H$ auxiliary gauge elimination** (eq. (2.12)): when $\kappa$ is
$\sigma$-invariant and nondegenerate on $\mathfrak{h}$, extremizing $\kappa(j_+ + A_+, j_- + A_-)$
over $A_+ \in \mathfrak{h}$ forces $A_- = -P_{\mathfrak h} j_-$ (and symmetrically
$A_+ = -P_{\mathfrak h} j_+$), reducing the action pairing to
$\kappa(j_+^{\mathfrak m}, j_-^{\mathfrak m}) = \kappa(j_+, P_{\mathfrak m} j_-)$. -/
theorem symmAction_eulerLagrange_iff [CharZero 𝕜] {σ : 𝔤 ≃ₗ⁅𝕜⁆ 𝔤} (hσ : σ.IsInvolutive)
    {κ : BilinForm 𝕜 𝔤} (hκσ : ∀ x y : 𝔤, κ (σ x) (σ y) = κ x y)
    (hκH : ∀ y ∈ σ.toLieHom.fixedSubalgebra,
      (∀ x ∈ σ.toLieHom.fixedSubalgebra, κ x y = 0) → y = 0)
    (jPlus jMinus : 𝔤) {AMinus : 𝔤} (hAM : AMinus ∈ σ.toLieHom.fixedSubalgebra) :
    let h2 : IsUnit (2 : 𝕜) := Ne.isUnit (by norm_num)
    ((∀ δA ∈ σ.toLieHom.fixedSubalgebra, κ δA (jMinus + AMinus) = 0) ↔
        AMinus = -σ.fixedProj h2 jMinus) ∧
      (∀ APlus ∈ σ.toLieHom.fixedSubalgebra,
        κ (jPlus + APlus) (jMinus + -σ.fixedProj h2 jMinus) =
          κ (σ.antiFixedProj h2 jPlus) (σ.antiFixedProj h2 jMinus) ∧
        κ (σ.antiFixedProj h2 jPlus) (σ.antiFixedProj h2 jMinus) =
          κ jPlus (σ.antiFixedProj h2 jMinus)) := by
  intro h2
  constructor
  · constructor
    · intro hEL
      have h0 : σ.fixedProj h2 jMinus + AMinus = 0 := by
        refine hκH _ (add_mem (hσ.fixedProj_mem h2 jMinus) hAM) fun δA hδA ↦ ?_
        have hM : κ δA (σ.antiFixedProj h2 jMinus) = 0 :=
          σ.bilinForm_apply_eq_zero_of_mem_fixedSubalgebra_of_mem_antiFixedSubmodule h2 hκσ
            hδA (hσ.antiFixedProj_mem h2 jMinus)
        have hsum : jMinus + AMinus =
            σ.antiFixedProj h2 jMinus + (σ.fixedProj h2 jMinus + AMinus) :=
          (congrArg (· + AMinus) (σ.fixedProj_apply_add_antiFixedProj_apply h2 jMinus)).symm.trans
            (by abel)
        have h1 := hEL δA hδA
        rw [hsum, BilinForm.add_right, hM, zero_add] at h1
        exact h1
      exact eq_neg_of_add_eq_zero_right h0
    · intro hEq δA hδA
      have hs := σ.fixedProj_apply_add_antiFixedProj_apply h2 jMinus
      rw [hEq, show jMinus + -σ.fixedProj h2 jMinus = σ.antiFixedProj h2 jMinus from
        (congrArg (· + -σ.fixedProj h2 jMinus) hs).symm.trans (by abel)]
      exact σ.bilinForm_apply_eq_zero_of_mem_fixedSubalgebra_of_mem_antiFixedSubmodule h2 hκσ
        hδA (hσ.antiFixedProj_mem h2 jMinus)
  · intro APlus hAP
    have hsplit := symmAction_gauge_splitting hσ hκσ jPlus jMinus hAP
      (neg_mem (hσ.fixedProj_mem h2 jMinus))
    dsimp only at hsplit
    rw [add_neg_cancel, BilinForm.zero_right, add_zero] at hsplit
    have h0 : κ (σ.fixedProj h2 jPlus) (σ.antiFixedProj h2 jMinus) = 0 :=
      σ.bilinForm_apply_eq_zero_of_mem_fixedSubalgebra_of_mem_antiFixedSubmodule h2 hκσ
        (hσ.fixedProj_mem h2 jPlus) (hσ.antiFixedProj_mem h2 jMinus)
    refine ⟨hsplit, ?_⟩
    conv_rhs =>
      rw [← σ.fixedProj_apply_add_antiFixedProj_apply h2 jPlus, BilinForm.add_left,
        h0, zero_add]

end SymmetricSpaceLax

/-! ## 4. Yang–Baxter PCM, Modified Classical Yang–Baxter Equation, and Drinfeld–Jimbo -/

section YangBaxterPCM

variable {𝕜 𝔤 : Type*} [CommRing 𝕜] [LieRing 𝔤] [LieAlgebra 𝕜 𝔤]

/-- Adjoint-dressed Yang–Baxter operator $\mathcal{R}_g = \mathrm{Ad}_g^{-1} \circ \mathcal{R}
\circ \mathrm{Ad}_g$ induced by a Lie algebra automorphism $\mathrm{Ad}_g : \mathfrak{g} \simeq
\mathfrak{g}$. -/
def dressedR (AdG : 𝔤 ≃ₗ⁅𝕜⁆ 𝔤) (R : Module.End 𝕜 𝔤) : Module.End 𝕜 𝔤 :=
  AdG.symm.toLinearMap.comp (R.comp AdG.toLinearMap)

theorem dressedR_def (AdG : 𝔤 ≃ₗ⁅𝕜⁆ 𝔤) (R : Module.End 𝕜 𝔤) :
    dressedR AdG R = AdG.symm.toLinearMap.comp (R.comp AdG.toLinearMap) := by rfl

@[simp] theorem dressedR_apply (AdG : 𝔤 ≃ₗ⁅𝕜⁆ 𝔤) (R : Module.End 𝕜 𝔤) (x : 𝔤) :
    dressedR AdG R x = AdG.symm (R (AdG x)) := by rfl

/-- Equivariance of the Yang–Baxter tensor under adjoint dressing. -/
theorem yangBaxterOp_dressedR (AdG : 𝔤 ≃ₗ⁅𝕜⁆ 𝔤) (R : Module.End 𝕜 𝔤) (x y : 𝔤) :
    LinearMap.yangBaxterOp (LieAlgebra.lieBracket 𝕜 𝔤) (dressedR AdG R) x y =
      AdG.symm (LinearMap.yangBaxterOp (LieAlgebra.lieBracket 𝕜 𝔤) R (AdG x) (AdG y)) := by
  simp only [LinearMap.yangBaxterOp_apply, LieAlgebra.lieBracket_apply, dressedR_apply, map_sub,
    map_add, LieEquiv.map_lie, LieEquiv.apply_symm_apply]

/-- `dressedR AdG R` satisfies the modified classical Yang–Baxter equation with parameter `t` if
and only if `R` does. -/
theorem dressedR_isMYBE_iff (AdG : 𝔤 ≃ₗ⁅𝕜⁆ 𝔤) (R : Module.End 𝕜 𝔤) (t : 𝕜) :
    LinearMap.IsMYBE (LieAlgebra.lieBracket 𝕜 𝔤) t (dressedR AdG R) ↔
      LinearMap.IsMYBE (LieAlgebra.lieBracket 𝕜 𝔤) t R := by
  simp only [LinearMap.isMYBE_def, yangBaxterOp_dressedR, LieAlgebra.lieBracket_apply]
  constructor
  · intro h u v
    have huv := h (AdG.symm u) (AdG.symm v)
    simp only [LieEquiv.apply_symm_apply] at huv
    have hsmul : t • ⁅AdG.symm u, AdG.symm v⁆ = AdG.symm (t • ⁅u, v⁆) := by
      rw [map_smul, LieEquiv.map_lie]
    exact AdG.symm.injective (huv.trans hsmul)
  · intro h x y
    rw [h (AdG x) (AdG y), map_smul, LieEquiv.map_lie, LieEquiv.symm_apply_apply,
      LieEquiv.symm_apply_apply]

/-- Skew-adjointness $\kappa(x, R y) + \kappa(R x, y) = 0$ ($R + R^{\mathrm{t}} = 0$) of a linear
endomorphism $R$ with respect to a bilinear form $\kappa$. -/
def IsSkewAdjoint (κ : BilinForm 𝕜 𝔤) (R : Module.End 𝕜 𝔤) : Prop :=
  ∀ x y : 𝔤, κ x (R y) + κ (R x) y = 0

theorem isSkewAdjoint_def (κ : BilinForm 𝕜 𝔤) (R : Module.End 𝕜 𝔤) :
    IsSkewAdjoint κ R ↔ ∀ x y : 𝔤, κ x (R y) + κ (R x) y = 0 := by rfl

@[simp] theorem isSkewAdjoint_iff (κ : BilinForm 𝕜 𝔤) (R : Module.End 𝕜 𝔤) :
    IsSkewAdjoint κ R ↔ ∀ x y : 𝔤, κ x (R y) + κ (R x) y = 0 := by rfl

/-- Adjoint dressing preserves `IsSkewAdjoint` whenever `AdG` preserves $\kappa$. -/
theorem dressedR_isSkewAdjoint {κ : BilinForm 𝕜 𝔤} {AdG : 𝔤 ≃ₗ⁅𝕜⁆ 𝔤} {R : Module.End 𝕜 𝔤}
    (hκ : ∀ x y : 𝔤, κ (AdG x) (AdG y) = κ x y) (hR : IsSkewAdjoint κ R) :
    IsSkewAdjoint κ (dressedR AdG R) := fun x y ↦ by
  rw [dressedR_apply, dressedR_apply, ← hκ x (AdG.symm (R (AdG y))),
    ← hκ (AdG.symm (R (AdG x))) y, AdG.apply_symm_apply, AdG.apply_symm_apply]
  exact hR (AdG x) (AdG y)

/-- Explicit bracket form of `LinearMap.IsMYBE`: $R$ satisfies `IsMYBE` with parameter $c^2$ if
and only if $[R x, R y] - R([x, R y] + [R x, y]) + c^2 [x, y] = 0$ for all $x, y \in \mathfrak{g}$
(incorporating the minus sign on the linear $R$-term). -/
theorem isMYBE_iff_mcYBE_eq_zero (cSq : 𝕜) (R : Module.End 𝕜 𝔤) :
    LinearMap.IsMYBE (LieAlgebra.lieBracket 𝕜 𝔤) cSq R ↔
      ∀ x y : 𝔤, ⁅R x, R y⁆ - R (⁅x, R y⁆ + ⁅R x, y⁆) + cSq • ⁅x, y⁆ = 0 := by
  rw [LinearMap.isMYBE_iff]; refine forall₂_congr fun x y ↦ ?_
  simp only [LieAlgebra.lieBracket_apply, map_add]
  exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by linear_combination (norm := abel) -h⟩

/-- **Klimčík's algebraic curvature identity for YB-PCM**: for $j_- = \xi(J_- - \eta R_g J_-)$ and
$j_+ = \xi(J_+ + \eta R_g J_+)$ differentiated via $\partial_\pm(R_g X) = R_g(\partial_\pm X) +
R_g([j_\pm, X]) - [j_\pm, R_g X]$, the Maurer–Cartan curvature of $(j_+, j_-)$ decomposes into the
curvature and conservation of $(J_+, J_-)$ plus the Yang–Baxter tensor of $R_g$. -/
theorem ybPcm_mcCurvature_identity (ξ η : 𝕜) (Rg : Module.End 𝕜 𝔤)
    (dJPlusMinus dJMinusPlus JPlus JMinus : 𝔤) :
    let jMinus : 𝔤 := ξ • (JMinus - η • Rg JMinus)
    let jPlus : 𝔤 := ξ • (JPlus + η • Rg JPlus)
    let djPlusMinus : 𝔤 :=
      ξ • (dJPlusMinus - η • (Rg dJPlusMinus + Rg ⁅jPlus, JMinus⁆ - ⁅jPlus, Rg JMinus⁆))
    let djMinusPlus : 𝔤 :=
      ξ • (dJMinusPlus + η • (Rg dJMinusPlus + Rg ⁅jMinus, JPlus⁆ - ⁅jMinus, Rg JPlus⁆))
    mcZeroCurvature djPlusMinus djMinusPlus jPlus jMinus =
      ξ • (mcZeroCurvature dJPlusMinus dJMinusPlus JPlus JMinus -
        η • Rg (dJPlusMinus + dJMinusPlus) +
        (ξ * η ^ 2) • LinearMap.yangBaxterOp (LieAlgebra.lieBracket 𝕜 𝔤) Rg JMinus JPlus +
        (ξ - 1) • ⁅JPlus, JMinus⁆) := by
  intro jMinus jPlus djPlusMinus djMinusPlus
  simp only [mcZeroCurvature_apply, LinearMap.yangBaxterOp_apply, LieAlgebra.lieBracket_apply,
    djPlusMinus, djMinusPlus, jMinus, jPlus]
  simp only [add_lie, sub_lie, lie_sub, smul_lie, lie_smul, map_add, map_sub, map_smul]
  rw [← lie_skew JPlus JMinus, ← lie_skew JPlus (Rg JMinus), ← lie_skew (Rg JPlus) JMinus,
    ← lie_skew (Rg JPlus) (Rg JMinus)]
  simp only [map_neg, smul_neg]; module

/-- **YB-PCM integrability equivalence**: over a field of characteristic zero, when $\eta \neq 0$
and $1 - \eta^2 c^2 \neq 0$, setting $\xi = (1 - \eta^2 c^2)^{-1}$ makes the conserved deformed
currents $(J_+, J_-)$ Maurer–Cartan flat for all Maurer–Cartan flat $(j_+, j_-)$ if and only if
$R$ satisfies the modified classical Yang–Baxter equation `IsMYBE` with parameter $c^2$. -/
theorem ybPcm_flat_iff_isMYBE {𝔽 𝔩 : Type*} [Field 𝔽] [CharZero 𝔽] [LieRing 𝔩] [LieAlgebra 𝔽 𝔩]
    {η cSq : 𝔽} (hη : η ≠ 0) (hξ : 1 - η ^ 2 * cSq ≠ 0)
    (AdG : 𝔩 ≃ₗ⁅𝔽⁆ 𝔩) (R : Module.End 𝔽 𝔩) :
    let ξ : 𝔽 := (1 - η ^ 2 * cSq)⁻¹
    let Rg : Module.End 𝔽 𝔩 := dressedR AdG R
    (∀ dJPlusMinus dJMinusPlus JPlus JMinus : 𝔩,
      IsLightConeConserved dJPlusMinus dJMinusPlus →
      IsMaurerCartanFlat
        (ξ • (dJPlusMinus -
          η • (Rg dJPlusMinus + Rg ⁅ξ • (JPlus + η • Rg JPlus), JMinus⁆ -
            ⁅ξ • (JPlus + η • Rg JPlus), Rg JMinus⁆)))
        (ξ • (dJMinusPlus +
          η • (Rg dJMinusPlus + Rg ⁅ξ • (JMinus - η • Rg JMinus), JPlus⁆ -
            ⁅ξ • (JMinus - η • Rg JMinus), Rg JPlus⁆)))
        (ξ • (JPlus + η • Rg JPlus)) (ξ • (JMinus - η • Rg JMinus)) →
      IsMaurerCartanFlat dJPlusMinus dJMinusPlus JPlus JMinus) ↔
      LinearMap.IsMYBE (LieAlgebra.lieBracket 𝔽 𝔩) cSq R := by
  intro ξ Rg
  have hξ_ne : ξ ≠ 0 := inv_ne_zero hξ
  have hξ_rel : (ξ - 1 : 𝔽) = ξ * η ^ 2 * cSq := by dsimp [ξ]; field_simp; ring
  have hdiff : ∀ dJ1 dJ2 JP JM : 𝔩, dJ1 + dJ2 = 0 →
      mcZeroCurvature
        (ξ • (dJ1 - η • (Rg dJ1 + Rg ⁅ξ • (JP + η • Rg JP), JM⁆ - ⁅ξ • (JP + η • Rg JP), Rg JM⁆)))
        (ξ • (dJ2 + η • (Rg dJ2 + Rg ⁅ξ • (JM - η • Rg JM), JP⁆ - ⁅ξ • (JM - η • Rg JM), Rg JP⁆)))
        (ξ • (JP + η • Rg JP)) (ξ • (JM - η • Rg JM)) =
      ξ • (mcZeroCurvature dJ1 dJ2 JP JM +
        (ξ * η ^ 2) • (LinearMap.yangBaxterOp (LieAlgebra.lieBracket 𝔽 𝔩) Rg JM JP -
          cSq • ⁅JM, JP⁆)) := fun dJ1 dJ2 JP JM hcons ↦ by
    rw [ybPcm_mcCurvature_identity ξ η Rg dJ1 dJ2 JP JM, hcons, map_zero, smul_zero, sub_zero,
      hξ_rel, ← lie_skew JM JP]; module
  rw [← dressedR_isMYBE_iff AdG R cSq, LinearMap.isMYBE_def]
  constructor
  · intro h x y
    set Δ : 𝔩 := LinearMap.yangBaxterOp (LieAlgebra.lieBracket 𝔽 𝔩) Rg x y - cSq • ⁅x, y⁆
    set dJ1 : 𝔩 := -(2 : 𝔽)⁻¹ • (⁅y, x⁆ + (ξ * η ^ 2) • Δ)
    have hcons : IsLightConeConserved dJ1 (-dJ1) := add_neg_cancel dJ1
    have hsum0 : mcZeroCurvature dJ1 (-dJ1) y x + (ξ * η ^ 2) • Δ = 0 := by
      rw [mcZeroCurvature_apply]; dsimp [dJ1]; module
    have hflat_j : IsMaurerCartanFlat
        (ξ • (dJ1 - η • (Rg dJ1 + Rg ⁅ξ • (y + η • Rg y), x⁆ - ⁅ξ • (y + η • Rg y), Rg x⁆)))
        (ξ • (-dJ1 + η • (Rg (-dJ1) + Rg ⁅ξ • (x - η • Rg x), y⁆ - ⁅ξ • (x - η • Rg x), Rg y⁆)))
        (ξ • (y + η • Rg y)) (ξ • (x - η • Rg x)) := by
      rw [isMaurerCartanFlat_def, hdiff dJ1 (-dJ1) y x hcons, hsum0, smul_zero]
    have hflat_J := (isMaurerCartanFlat_def _ _ _ _).mp (h dJ1 (-dJ1) y x hcons hflat_j)
    rw [hflat_J, zero_add, smul_eq_zero] at hsum0
    have hΔ0 : Δ = 0 := hsum0.resolve_left (mul_ne_zero hξ_ne (pow_ne_zero 2 hη))
    simpa only [LieAlgebra.lieBracket_apply] using sub_eq_zero.mp hΔ0
  · intro h dJ1 dJ2 JP JM hcons hflat
    have hd := hdiff dJ1 dJ2 JP JM hcons
    rw [(isMaurerCartanFlat_def _ _ _ _).mp hflat, h JM JP, LieAlgebra.lieBracket_apply, sub_self,
      smul_zero, add_zero, eq_comm, smul_eq_zero] at hd
    exact hd.resolve_left hξ_ne

end YangBaxterPCM

/-! ### Drinfeld–Jimbo $r$-Matrix and Non-Split Resolvent -/

section DrinfeldJimbo

variable {𝕜 𝔤 : Type*} [CommRing 𝕜] [LieRing 𝔤] [LieAlgebra 𝕜 𝔤]

/-- Abstract Cartan–Weyl Drinfeld–Jimbo operator $\mathcal{R}^{\mathrm{DJ}} = c(P_+ - P_-)$
associated with projections $P_+, P_-$ onto complementary nilpotent subalgebras
$\mathfrak{n}_+, \mathfrak{n}_-$ normalized by an abelian Cartan complement $\mathfrak{h}$. -/
def drinfeldJimboR (c : 𝕜) (PPlus PMinus : Module.End 𝕜 𝔤) : Module.End 𝕜 𝔤 := c • (PPlus - PMinus)

theorem drinfeldJimboR_def (c : 𝕜) (PPlus PMinus : Module.End 𝕜 𝔤) :
    drinfeldJimboR c PPlus PMinus = c • (PPlus - PMinus) := by rfl

@[simp] theorem drinfeldJimboR_apply (c : 𝕜) (PPlus PMinus : Module.End 𝕜 𝔤) (x : 𝔤) :
    drinfeldJimboR c PPlus PMinus x = c • (PPlus x - PMinus x) := by simp [drinfeldJimboR_def]

/-- **General triangular Drinfeld–Jimbo theorem**: if $\mathfrak{g} = \mathfrak{n}_+ \oplus
\mathfrak{h} \oplus \mathfrak{n}_-$ where $\mathfrak{n}_\pm$ are Lie subalgebras, $\mathfrak{h}$
is abelian, and $[\mathfrak{h}, \mathfrak{n}_\pm] \subseteq \mathfrak{n}_\pm$, then
`drinfeldJimboR c PPlus PMinus` solves `LinearMap.IsMYBE` with parameter $c^2$. -/
theorem drinfeldJimboR_isMYBE (c : 𝕜)
    {NPlus H NMinus : LieSubalgebra 𝕜 𝔤} {PPlus PZero PMinus : Module.End 𝕜 𝔤}
    (hsum : PPlus + PZero + PMinus = LinearMap.id)
    (hmemP : ∀ x : 𝔤, PPlus x ∈ NPlus) (hmem0 : ∀ x : 𝔤, PZero x ∈ H)
    (hmemM : ∀ x : 𝔤, PMinus x ∈ NMinus)
    (hactP : ∀ x ∈ NPlus, PPlus x = x ∧ PMinus x = 0)
    (hact0 : ∀ x ∈ H, PPlus x = 0 ∧ PMinus x = 0)
    (hactM : ∀ x ∈ NMinus, PPlus x = 0 ∧ PMinus x = x)
    (hH_ab : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0)
    (hHNPlus : ∀ x ∈ H, ∀ y ∈ NPlus, ⁅x, y⁆ ∈ NPlus)
    (hHNMinus : ∀ x ∈ H, ∀ y ∈ NMinus, ⁅x, y⁆ ∈ NMinus) :
    LinearMap.IsMYBE (LieAlgebra.lieBracket 𝕜 𝔤) (c ^ 2) (drinfeldJimboR c PPlus PMinus) := by
  set R := drinfeldJimboR c PPlus PMinus
  set YB := LinearMap.yangBaxterOp (LieAlgebra.lieBracket 𝕜 𝔤) R
  have hRP : ∀ x ∈ NPlus, R x = c • x := fun x hx ↦ by
    rcases hactP x hx with ⟨h1, h2⟩; simp [R, h1, h2]
  have hR0 : ∀ x ∈ H, R x = 0 := fun x hx ↦ by rcases hact0 x hx with ⟨h1, h2⟩; simp [R, h1, h2]
  have hRM : ∀ x ∈ NMinus, R x = -(c • x) := fun x hx ↦ by
    rcases hactM x hx with ⟨h1, h2⟩; simp [R, h1, h2]
  have hYB_PP : ∀ x ∈ NPlus, ∀ y ∈ NPlus, YB x y = c ^ 2 • ⁅x, y⁆ := fun x hx y hy ↦ by
    rw [LinearMap.yangBaxterOp_apply]; simp only [LieAlgebra.lieBracket_apply]
    rw [hRP x hx, hRP y hy]; simp only [smul_lie, lie_smul, map_smul, hRP _ (NPlus.lie_mem hx hy)]
    module
  have hYB_MM : ∀ x ∈ NMinus, ∀ y ∈ NMinus, YB x y = c ^ 2 • ⁅x, y⁆ := fun x hx y hy ↦ by
    rw [LinearMap.yangBaxterOp_apply]; simp only [LieAlgebra.lieBracket_apply]
    rw [hRM x hx, hRM y hy]; simp only [neg_lie, lie_neg, smul_lie, lie_smul, map_neg, map_smul]
    rw [hRM _ (NMinus.lie_mem hx hy)]; module
  have hYB_00 : ∀ x ∈ H, ∀ y ∈ H, YB x y = c ^ 2 • ⁅x, y⁆ := fun x hx y hy ↦ by
    rw [LinearMap.yangBaxterOp_apply]
    simp [LieAlgebra.lieBracket_apply, hR0 x hx, hR0 y hy, hH_ab x hx y hy]
  have hYB_0P : ∀ x ∈ H, ∀ y ∈ NPlus, YB x y = c ^ 2 • ⁅x, y⁆ := fun x hx y hy ↦ by
    rw [LinearMap.yangBaxterOp_apply]; simp only [LieAlgebra.lieBracket_apply]
    rw [hR0 x hx, hRP y hy]; simp only [zero_lie, lie_smul, map_zero, map_smul]
    rw [hRP _ (hHNPlus x hx y hy)]; module
  have hYB_0M : ∀ x ∈ H, ∀ y ∈ NMinus, YB x y = c ^ 2 • ⁅x, y⁆ := fun x hx y hy ↦ by
    rw [LinearMap.yangBaxterOp_apply]; simp only [LieAlgebra.lieBracket_apply]
    rw [hR0 x hx, hRM y hy]; simp only [zero_lie, lie_neg, lie_smul, map_zero, map_neg, map_smul]
    rw [hRM _ (hHNMinus x hx y hy)]; module
  have hYB_PM : ∀ x ∈ NPlus, ∀ y ∈ NMinus, YB x y = c ^ 2 • ⁅x, y⁆ := fun x hx y hy ↦ by
    rw [LinearMap.yangBaxterOp_apply]; simp only [LieAlgebra.lieBracket_apply]
    rw [hRP x hx, hRM y hy]; simp only [smul_lie, lie_neg, lie_smul, map_neg, map_smul]; module
  have hswap : ∀ u v : 𝔤, YB u v = c ^ 2 • ⁅u, v⁆ → YB v u = c ^ 2 • ⁅v, u⁆ := fun u v huv ↦ by
    rw [LinearMap.yangBaxterOp_swap (LieAlgebra.lieBracket 𝕜 𝔤)
      (LieAlgebra.lieBracket_self (R := 𝕜) (L := 𝔤)) R u v, huv, ← lie_skew v u, smul_neg]
  rw [LinearMap.isMYBE_def]; intro x y
  have hx : x = PPlus x + PZero x + PMinus x := by
    simpa [LinearMap.add_apply] using (DFunLike.congr_fun hsum x).symm
  have hy : y = PPlus y + PZero y + PMinus y := by
    simpa [LinearMap.add_apply] using (DFunLike.congr_fun hsum y).symm
  change YB x y = _
  rw [hx, hy]; simp only [map_add, LinearMap.add_apply, smul_add]
  rw [hYB_PP _ (hmemP x) _ (hmemP y), hswap _ _ (hYB_0P _ (hmem0 y) _ (hmemP x)),
    hYB_PM _ (hmemP x) _ (hmemM y), hYB_0P _ (hmem0 x) _ (hmemP y),
    hYB_00 _ (hmem0 x) _ (hmem0 y), hYB_0M _ (hmem0 x) _ (hmemM y),
    hswap _ _ (hYB_PM _ (hmemP y) _ (hmemM x)), hswap _ _ (hYB_0M _ (hmem0 y) _ (hmemM x)),
    hYB_MM _ (hmemM x) _ (hmemM y)]
  simp only [LieAlgebra.lieBracket_apply]

/-- Cubic identity $(\mathcal{R}^{\mathrm{DJ}})^3 = c^2 \mathcal{R}^{\mathrm{DJ}}$ for orthogonal
idempotents $P_+, P_-$, specializing to $R^3 = -R$ in the non-split case $c^2 = -1$. -/
theorem drinfeldJimboR_cube (c : 𝕜) {PPlus PMinus : Module.End 𝕜 𝔤}
    (hPP : PPlus * PPlus = PPlus) (hMM : PMinus * PMinus = PMinus)
    (hPM : PPlus * PMinus = 0) (hMP : PMinus * PPlus = 0) :
    drinfeldJimboR c PPlus PMinus ^ 3 = c ^ 2 • drinfeldJimboR c PPlus PMinus := by
  have hsq : (PPlus - PMinus) * (PPlus - PMinus) = PPlus + PMinus := by
    rw [mul_sub, sub_mul, sub_mul, hPP, hPM, hMP, hMM, sub_zero, zero_sub, sub_neg_eq_add]
  have hcb : (PPlus - PMinus) ^ 3 = PPlus - PMinus := by
    rw [pow_succ, pow_two, hsq, add_mul, mul_sub, mul_sub, hPP, hPM, hMP, hMM]; abel
  rw [drinfeldJimboR_def, smul_pow, hcb, pow_succ, mul_smul]

end DrinfeldJimbo

section DrinfeldJimboSl2

variable {𝕜 : Type*} [CommRing 𝕜]

/-- Concrete Cartan–Weyl Drinfeld–Jimbo $r$-matrix on $\mathfrak{sl}_2(\mathbb{k})$, mapping
$E_{01} \mapsto c E_{01}$, $E_{10} \mapsto -c E_{10}$, and $H = E_{00} - E_{11} \mapsto 0$. -/
def drinfeldJimboSl2 (c : 𝕜) : Module.End 𝕜 (LieAlgebra.SpecialLinear.sl (Fin 2) 𝕜) where
  toFun X := ⟨Matrix.of ![![0, c * X.1 0 1], ![-(c * X.1 1 0), 0]],
    by simp [Matrix.trace, Fin.sum_univ_two]⟩
  map_add' X Y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r X := by ext i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_mul] <;> ring

theorem drinfeldJimboSl2_def (c : 𝕜) (X : LieAlgebra.SpecialLinear.sl (Fin 2) 𝕜) :
    (drinfeldJimboSl2 c X : Matrix (Fin 2) (Fin 2) 𝕜) =
      Matrix.of ![![0, c * X.1 0 1], ![-(c * X.1 1 0), 0]] := by rfl

@[simp] theorem drinfeldJimboSl2_apply_val (c : 𝕜) (X : LieAlgebra.SpecialLinear.sl (Fin 2) 𝕜) :
    (drinfeldJimboSl2 c X : Matrix (Fin 2) (Fin 2) 𝕜) =
      Matrix.of ![![0, c * X.1 0 1], ![-(c * X.1 1 0), 0]] := by rfl

/-- Action of `drinfeldJimboSl2 c` on the Cartan–Weyl basis $(E_+, E_-, H)$ of $\mathfrak{sl}_2$. -/
theorem drinfeldJimboSl2_cartanWeyl_basis (c : 𝕜) :
    let EPlus := LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 (by decide) (1 : 𝕜)
    let EMinus := LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 (by decide) (1 : 𝕜)
    let H := LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : 𝕜)
    drinfeldJimboSl2 c EPlus = c • EPlus ∧
      drinfeldJimboSl2 c EMinus = -(c • EMinus) ∧
      drinfeldJimboSl2 c H = 0 := by
  intro EPlus EMinus H
  refine ⟨?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [EPlus, EMinus, H, LieAlgebra.SpecialLinear.val_single,
      LieAlgebra.SpecialLinear.val_singleSubSingle])

/-- `drinfeldJimboSl2 c` is skew-adjoint with respect to the trace form on $\mathfrak{sl}_2$. -/
theorem drinfeldJimboSl2_isSkewAdjoint (c : 𝕜) :
    IsSkewAdjoint (LieAlgebra.SpecialLinear.traceBilinForm (Fin 2) 𝕜) (drinfeldJimboSl2 c) := by
  intro X Y
  rw [LieAlgebra.SpecialLinear.traceBilinForm_apply, LieAlgebra.SpecialLinear.traceBilinForm_apply]
  simp only [drinfeldJimboSl2_apply_val, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `drinfeldJimboSl2 c` solves the modified classical Yang–Baxter equation on $\mathfrak{sl}_2$
with parameter $c^2$. -/
theorem drinfeldJimboSl2_isMYBE (c : 𝕜) :
    LinearMap.IsMYBE (LieAlgebra.lieBracket 𝕜 (LieAlgebra.SpecialLinear.sl (Fin 2) 𝕜)) (c ^ 2)
      (drinfeldJimboSl2 c) := by
  rw [LinearMap.isMYBE_iff]; intro X Y
  have hX : X.1 1 1 = -X.1 0 0 := eq_neg_of_add_eq_zero_right <| by
    have hx2 : X.1.trace = 0 := LinearMap.mem_ker.mp X.2
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hx2
  have hY : Y.1 1 1 = -Y.1 0 0 := eq_neg_of_add_eq_zero_right <| by
    have hy2 : Y.1.trace = 0 := LinearMap.mem_ker.mp Y.2
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hy2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [LieAlgebra.lieBracket_apply, drinfeldJimboSl2_apply_val, Ring.lie_def,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hX, hY, smul_eq_mul] <;>
    ring

/-- Non-split cubic identity `(drinfeldJimboSl2 c) ^ 3 = -drinfeldJimboSl2 c` when $c^2 = -1$. -/
theorem drinfeldJimboSl2_cube_of_sq_eq_neg_one {c : 𝕜} (hc : c ^ 2 = -1) :
    drinfeldJimboSl2 c ^ 3 = -drinfeldJimboSl2 c := by
  ext X i j
  have hpow3 : drinfeldJimboSl2 c ^ 3 =
      (drinfeldJimboSl2 c).comp ((drinfeldJimboSl2 c).comp (drinfeldJimboSl2 c)) := by
    rw [pow_succ, pow_two, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc]
  have hc3 : c * (c * (c * X.1 0 1)) = -(c * X.1 0 1) := by linear_combination c * X.1 0 1 * hc
  have hc3' : -(c * (c * (c * X.1 1 0))) = c * X.1 1 0 := by linear_combination -c * X.1 1 0 * hc
  rw [hpow3]; fin_cases i <;> fin_cases j <;> simp [drinfeldJimboSl2_apply_val, hc3, hc3']

/-- Exact closed-form resolvent $1 + \frac{\eta^2}{1 + \eta^2} R^2 + \frac{\eta}{1 + \eta^2} R$
of $(1 - \eta R)$ for any operator satisfying the non-split cubic relation $R^3 = -R$. -/
def nonSplitResolvent {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    (η : 𝔽) (R : Module.End 𝔽 V) : Module.End 𝔽 V :=
  1 + (η ^ 2 / (1 + η ^ 2)) • R ^ 2 + (η / (1 + η ^ 2)) • R

theorem nonSplitResolvent_def {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    (η : 𝔽) (R : Module.End 𝔽 V) :
    nonSplitResolvent η R = 1 + (η ^ 2 / (1 + η ^ 2)) • R ^ 2 + (η / (1 + η ^ 2)) • R := by rfl

@[simp] theorem nonSplitResolvent_apply {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    (η : 𝔽) (R : Module.End 𝔽 V) (v : V) :
    nonSplitResolvent η R v =
      v + (η ^ 2 / (1 + η ^ 2)) • (R ^ 2) v + (η / (1 + η ^ 2)) • R v := by
  simp [nonSplitResolvent_def]

/-- Exact operator inversion $(1 - \eta R) \circ \mathrm{nonSplitResolvent}(\eta, R) = 1$ and
$\mathrm{nonSplitResolvent}(\eta, R) \circ (1 - \eta R) = 1$ whenever $R^3 = -R$ and
$1 + \eta^2 \neq 0$. -/
theorem mul_nonSplitResolvent {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {η : 𝔽} (hη : 1 + η ^ 2 ≠ 0) {R : Module.End 𝔽 V} (hR : R ^ 3 = -R) :
    (1 - η • R) * nonSplitResolvent η R = 1 ∧
      nonSplitResolvent η R * (1 - η • R) = 1 := by
  have hc1 : η / (1 + η ^ 2) - η + η * (η ^ 2 / (1 + η ^ 2)) = 0 := by field_simp; ring
  have hc2 : η ^ 2 / (1 + η ^ 2) - η * (η / (1 + η ^ 2)) = 0 := by field_simp; ring
  have hRR2 : R * R ^ 2 = -R := by rw [← pow_succ', hR]
  have hR2R : R ^ 2 * R = -R := by rw [← pow_succ, hR]
  have hRR : R * R = R ^ 2 := (sq R).symm
  constructor
  · rw [nonSplitResolvent_def, mul_add, mul_add, sub_mul, sub_mul, sub_mul]
    simp only [mul_one, one_mul, smul_mul_assoc, mul_smul_comm, hRR2, hRR]
    linear_combination (norm := module) hc1 • R + hc2 • R ^ 2
  · rw [nonSplitResolvent_def, mul_sub, add_mul, add_mul, add_mul, add_mul]
    simp only [mul_one, one_mul, smul_mul_assoc, mul_smul_comm, hR2R, hRR]
    linear_combination (norm := module) hc1 • R + hc2 • R ^ 2

/-- **1-loop YB-PCM RG first integral**: along the coupled 1-loop RG flow
$\dot{\eta} = C (1 + \eta^2)^2$ and $\dot{(\lambda^2)} = -C \lambda^2 (1 + \eta^2)^2 / \eta$, the
product $\eta(t) \lambda^2(t)$ is an exact RG invariant ($\frac{d}{dt}(\eta \lambda^2) = 0$). -/
theorem ybPcm_rg_invariant_deriv_eq_zero {η lamSq : ℝ → ℝ} {C t : ℝ}
    (hη_diff : DifferentiableAt ℝ η t) (hlam_diff : DifferentiableAt ℝ lamSq t)
    (hη_ne : η t ≠ 0) (hη : deriv η t = C * (1 + η t ^ 2) ^ 2)
    (hlam : deriv lamSq t = -C * lamSq t * (1 + η t ^ 2) ^ 2 / η t) :
    deriv (fun s ↦ η s * lamSq s) t = 0 := by
  have hd : HasDerivAt (fun s ↦ η s * lamSq s) (deriv η t * lamSq t + η t * deriv lamSq t) t :=
    hη_diff.hasDerivAt.mul hlam_diff.hasDerivAt
  rw [hd.deriv, hη, hlam]; field_simp; ring

end DrinfeldJimboSl2

/-! ## 5. Yang–Baxter $G/H$ Lax Connection and 1-Loop RG Flow -/

section YangBaxterSymmetricSpaceField

variable {𝕜 𝔤 : Type*} [Field 𝕜] [LieRing 𝔤] [LieAlgebra 𝕜 𝔤]

/-- Positive light-cone component $L_+(z) = B_+ + \mu \frac{1 + z}{1 - z} K_+$ of the repaired
Delduc–Magro–Vicedo Yang–Baxter $G/H$ Lax connection (with $\mu = \sqrt{1 - \kappa^2}$ in the
non-split compact regime $\eta = i\kappa$, $c^2 = -1$). -/
def ybSymmDMVLaxPlus (z μ : 𝕜) (BPlus KPlus : 𝔤) : 𝔤 := symmLaxPlus z BPlus (μ • KPlus)

theorem ybSymmDMVLaxPlus_def (z μ : 𝕜) :
    ybSymmDMVLaxPlus (𝔤 := 𝔤) z μ = fun BPlus KPlus ↦ symmLaxPlus z BPlus (μ • KPlus) := by rfl

@[simp] theorem ybSymmDMVLaxPlus_apply (z μ : 𝕜) (BPlus KPlus : 𝔤) :
    ybSymmDMVLaxPlus z μ BPlus KPlus = BPlus + (μ * ((1 + z) / (1 - z))) • KPlus := by
  simp [ybSymmDMVLaxPlus, symmLaxPlus_apply, smul_smul, mul_comm]

/-- Negative light-cone component $L_-(z) = B_- + \mu \frac{1 - z}{1 + z} K_-$ of the repaired
Delduc–Magro–Vicedo Yang–Baxter $G/H$ Lax connection. -/
def ybSymmDMVLaxMinus (z μ : 𝕜) (BMinus KMinus : 𝔤) : 𝔤 := symmLaxMinus z BMinus (μ • KMinus)

theorem ybSymmDMVLaxMinus_def (z μ : 𝕜) :
    ybSymmDMVLaxMinus (𝔤 := 𝔤) z μ = fun BMinus KMinus ↦ symmLaxMinus z BMinus (μ • KMinus) := by
  rfl

@[simp] theorem ybSymmDMVLaxMinus_apply (z μ : 𝕜) (BMinus KMinus : 𝔤) :
    ybSymmDMVLaxMinus z μ BMinus KMinus = BMinus + (μ * ((1 - z) / (1 + z))) • KMinus := by
  simp [ybSymmDMVLaxMinus, symmLaxMinus_apply, smul_smul, mul_comm]

/-- In the undeformed limit $\kappa = 0$ ($\mu = 1$), the repaired Delduc–Magro–Vicedo Lax
connection recovers the symmetric-space light-cone Lax connection `(symmLaxPlus, symmLaxMinus)`. -/
theorem ybSymmDMVLax_at_zero (z : 𝕜) (BPlus KPlus BMinus KMinus : 𝔤) :
    ybSymmDMVLaxPlus z 1 BPlus KPlus = symmLaxPlus z BPlus KPlus ∧
      ybSymmDMVLaxMinus z 1 BMinus KMinus = symmLaxMinus z BMinus KMinus := by
  simp [ybSymmDMVLaxPlus, ybSymmDMVLaxMinus]

/-- **Exact YB-$G/H$ Maurer–Cartan curvature identity**: for $j_+ = B_+ + K_+ + \eta R_g K_+$ and
$j_- = B_- + K_- - \eta R_g K_-$ differentiated via $\partial_\pm(R_g X) = R_g(\partial_\pm X) +
R_g([j_\pm, X]) - [j_\pm, R_g X]$, the Maurer–Cartan curvature of $(j_+, j_-)$ decomposes into the
$\mathfrak{h}$-curvature, the $B$-covariant difference and sum of $(K_+, K_-)$, and the Yang–Baxter
tensor of $R_g$. -/
theorem ybSymm_mcCurvature_identity (η cSq : 𝕜) (Rg : Module.End 𝕜 𝔤)
    (dBPlusMinus dBMinusPlus dKPlusMinus dKMinusPlus BPlus BMinus KPlus KMinus : 𝔤) :
    let jPlus : 𝔤 := BPlus + KPlus + η • Rg KPlus
    let jMinus : 𝔤 := BMinus + KMinus - η • Rg KMinus
    let djPlusMinus : 𝔤 := dBPlusMinus + dKPlusMinus -
      η • (Rg dKPlusMinus + Rg ⁅jPlus, KMinus⁆ - ⁅jPlus, Rg KMinus⁆)
    let djMinusPlus : 𝔤 := dBMinusPlus + dKMinusPlus +
      η • (Rg dKMinusPlus + Rg ⁅jMinus, KPlus⁆ - ⁅jMinus, Rg KPlus⁆)
    mcZeroCurvature djPlusMinus djMinusPlus jPlus jMinus =
      (dBPlusMinus - dBMinusPlus + ⁅BPlus, BMinus⁆ + (1 - η ^ 2 * cSq) • ⁅KPlus, KMinus⁆) +
        ((dKPlusMinus + ⁅BPlus, KMinus⁆) - (dKMinusPlus + ⁅BMinus, KPlus⁆)) -
        η • Rg ((dKPlusMinus + ⁅BPlus, KMinus⁆) + (dKMinusPlus + ⁅BMinus, KPlus⁆)) -
        η ^ 2 • (LinearMap.yangBaxterOp (LieAlgebra.lieBracket 𝕜 𝔤) Rg KPlus KMinus -
          cSq • ⁅KPlus, KMinus⁆) := by
  intro jPlus jMinus djPlusMinus djMinusPlus
  simp only [mcZeroCurvature_apply, LinearMap.yangBaxterOp_apply, LieAlgebra.lieBracket_apply,
    djPlusMinus, djMinusPlus, jPlus, jMinus]
  simp only [add_lie, sub_lie, lie_add, lie_sub, smul_lie, lie_smul, map_add, map_sub, map_smul]
  rw [← lie_skew BMinus KPlus, ← lie_skew KMinus KPlus, ← lie_skew BMinus (Rg KPlus),
    ← lie_skew KMinus (Rg KPlus), ← lie_skew (Rg KMinus) KPlus,
    ← lie_skew (Rg KMinus) (Rg KPlus)]
  simp only [map_neg, smul_neg]; module

section CharZero

variable [CharZero 𝕜]

/-- **YB-$G/H$ auxiliary gauge elimination (constructive form)**: if $X \in \mathfrak{g}$ solves
$(1 - \eta \mathcal{R}_g P_{\mathfrak m}) X = j_-^{\mathfrak m}$, then $J_- = P_{\mathfrak m} X
\in \mathfrak{m}$ and $A_- = -(P_{\mathfrak h} j_- + P_{\mathfrak h} X) \in \mathfrak{h}$
satisfy $(1 - \eta \mathcal{R}_g) J_- = j_- + A_-$ and reduce the gauged YB-$G/H$ Lagrangian to
$\kappa(j_+^{\mathfrak m}, X)$ for every $A_+ \in \mathfrak{h}$. -/
theorem ybSymm_gauge_elimination {σ : 𝔤 ≃ₗ⁅𝕜⁆ 𝔤} (hσ : σ.IsInvolutive)
    {κ : BilinForm 𝕜 𝔤} (hκσ : ∀ x y : 𝔤, κ (σ x) (σ y) = κ x y)
    (η : 𝕜) (Rg : Module.End 𝕜 𝔤) {jPlus jMinus X : 𝔤}
    (hX : ((1 : Module.End 𝕜 𝔤) - η • Rg.comp
        (σ.antiFixedProj (Ne.isUnit (by norm_num : (2 : 𝕜) ≠ 0)))) X =
      σ.antiFixedProj (Ne.isUnit (by norm_num : (2 : 𝕜) ≠ 0)) jMinus) :
    let h2 : IsUnit (2 : 𝕜) := Ne.isUnit (by norm_num)
    let JMinus : 𝔤 := σ.antiFixedProj h2 X
    let AMinus : 𝔤 := -(σ.fixedProj h2 jMinus + σ.fixedProj h2 X)
    JMinus ∈ σ.antiFixedSubmodule ∧ AMinus ∈ σ.toLieHom.fixedSubalgebra ∧
      ((1 : Module.End 𝕜 𝔤) - η • Rg) JMinus = jMinus + AMinus ∧
      ∀ APlus ∈ σ.toLieHom.fixedSubalgebra,
        κ (jPlus + APlus) JMinus = κ (σ.antiFixedProj h2 jPlus) X := by
  intro h2 JMinus AMinus
  refine ⟨hσ.antiFixedProj_mem h2 X,
    neg_mem (add_mem (hσ.fixedProj_mem h2 jMinus) (hσ.fixedProj_mem h2 X)), ?_, ?_⟩
  · have hsumX := σ.fixedProj_apply_add_antiFixedProj_apply h2 X
    have hsumJ := σ.fixedProj_apply_add_antiFixedProj_apply h2 jMinus
    simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply,
      LinearMap.comp_apply] at hX ⊢
    change JMinus - η • Rg JMinus = jMinus + AMinus
    have h1 : JMinus = X - σ.fixedProj h2 X := eq_sub_of_add_eq' hsumX
    have h2' : σ.antiFixedProj h2 jMinus = jMinus - σ.fixedProj h2 jMinus := eq_sub_of_add_eq' hsumJ
    calc
      JMinus - η • Rg JMinus = (X - η • Rg JMinus) - σ.fixedProj h2 X := by rw [h1]; abel
      _ = σ.antiFixedProj h2 jMinus - σ.fixedProj h2 X := by rw [hX]
      _ = jMinus + AMinus := by rw [h2']; dsimp only [AMinus]; abel
  · intro APlus hAP
    have hJ : jPlus + APlus = σ.antiFixedProj h2 jPlus + (σ.fixedProj h2 jPlus + APlus) :=
      (congrArg (· + APlus) (σ.fixedProj_apply_add_antiFixedProj_apply h2 jPlus)).symm.trans
        (by abel)
    have h01 : κ (σ.fixedProj h2 jPlus + APlus) JMinus = 0 :=
      σ.bilinForm_apply_eq_zero_of_mem_fixedSubalgebra_of_mem_antiFixedSubmodule h2 hκσ
        (add_mem (hσ.fixedProj_mem h2 jPlus) hAP) (hσ.antiFixedProj_mem h2 X)
    have h02 : κ (σ.antiFixedProj h2 jPlus) (σ.fixedProj h2 X) = 0 :=
      σ.bilinForm_apply_eq_zero_of_mem_antiFixedSubmodule_of_mem_fixedSubalgebra h2 hκσ
        (hσ.antiFixedProj_mem h2 jPlus) (hσ.fixedProj_mem h2 X)
    have hXsum := σ.fixedProj_apply_add_antiFixedProj_apply h2 X
    rw [hJ, BilinForm.add_left, h01, add_zero]
    conv_rhs => rw [← hXsum, BilinForm.add_right, h02, zero_add]

/-- **YB-$G/H$ auxiliary gauge elimination (on-shell saddle point)**: if $\kappa$ is nondegenerate
on $\mathfrak{h}$ and $(1 - \eta \mathcal{R}_g P_{\mathfrak m})$ is injective with solution
$X$, then any on-shell current $J_-$ satisfying $(1 - \eta \mathcal{R}_g) J_- = j_- + A_-$
($A_- \in \mathfrak{h}$) and the $\delta A_+$-equation of motion $\kappa(\delta A, J_-) = 0$
($\forall \delta A \in \mathfrak{h}$) necessarily satisfies $J_- = P_{\mathfrak m} X \in
\mathfrak{m}$ and $\kappa(j_+ + A_+, J_-) = \kappa(j_+^{\mathfrak m}, X)$. -/
theorem ybSymm_gauge_elimination_on_shell {σ : 𝔤 ≃ₗ⁅𝕜⁆ 𝔤} (hσ : σ.IsInvolutive)
    {κ : BilinForm 𝕜 𝔤} (hκσ : ∀ x y : 𝔤, κ (σ x) (σ y) = κ x y)
    (hκH : ∀ y ∈ σ.toLieHom.fixedSubalgebra,
      (∀ x ∈ σ.toLieHom.fixedSubalgebra, κ x y = 0) → y = 0)
    (η : 𝕜) (Rg : Module.End 𝕜 𝔤) {jPlus jMinus X JMinus AMinus : 𝔤}
    (hInj : Function.Injective ((1 : Module.End 𝕜 𝔤) -
      η • Rg.comp (σ.antiFixedProj (Ne.isUnit (by norm_num : (2 : 𝕜) ≠ 0)))))
    (hX : ((1 : Module.End 𝕜 𝔤) - η • Rg.comp
        (σ.antiFixedProj (Ne.isUnit (by norm_num : (2 : 𝕜) ≠ 0)))) X =
      σ.antiFixedProj (Ne.isUnit (by norm_num : (2 : 𝕜) ≠ 0)) jMinus)
    (hAM : AMinus ∈ σ.toLieHom.fixedSubalgebra)
    (hJeq : ((1 : Module.End 𝕜 𝔤) - η • Rg) JMinus = jMinus + AMinus)
    (hEL : ∀ δA ∈ σ.toLieHom.fixedSubalgebra, κ δA JMinus = 0) :
    let h2 : IsUnit (2 : 𝕜) := Ne.isUnit (by norm_num)
    JMinus ∈ σ.antiFixedSubmodule ∧ JMinus = σ.antiFixedProj h2 X ∧
      ∀ APlus ∈ σ.toLieHom.fixedSubalgebra,
        κ (jPlus + APlus) JMinus = κ (σ.antiFixedProj h2 jPlus) X := by
  intro h2
  have hPh0 : σ.fixedProj h2 JMinus = 0 := by
    refine hκH _ (hσ.fixedProj_mem h2 JMinus) fun δA hδA ↦ ?_
    have h0m : κ δA (σ.antiFixedProj h2 JMinus) = 0 :=
      σ.bilinForm_apply_eq_zero_of_mem_fixedSubalgebra_of_mem_antiFixedSubmodule h2 hκσ
        hδA (hσ.antiFixedProj_mem h2 JMinus)
    have htot := hEL δA hδA
    rw [← σ.fixedProj_apply_add_antiFixedProj_apply h2 JMinus, BilinForm.add_right, h0m,
      add_zero] at htot
    exact htot
  have hJmem : JMinus ∈ σ.antiFixedSubmodule := by
    have hJ := σ.fixedProj_apply_add_antiFixedProj_apply h2 JMinus
    rw [hPh0, zero_add] at hJ; rw [← hJ]; exact hσ.antiFixedProj_mem h2 JMinus
  have hPmJ : σ.antiFixedProj h2 JMinus = JMinus :=
    σ.antiFixedProj_apply_of_mem_antiFixedSubmodule h2 hJmem
  let Y : 𝔤 := JMinus + η • σ.fixedProj h2 (Rg JMinus)
  have hPmY : σ.antiFixedProj h2 Y = JMinus := by
    have h0 : σ.antiFixedProj h2 (σ.fixedProj h2 (Rg JMinus)) = 0 :=
      σ.antiFixedProj_apply_of_mem_fixedSubalgebra h2 (hσ.fixedProj_mem h2 (Rg JMinus))
    dsimp only [Y]; rw [map_add, map_smul, hPmJ, h0, smul_zero, add_zero]
  have hYX_eq : ((1 : Module.End 𝕜 𝔤) - η • Rg.comp (σ.antiFixedProj h2)) Y =
      σ.antiFixedProj h2 jMinus := by
    simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply,
      LinearMap.comp_apply, hPmY]
    have hRgSum := σ.fixedProj_apply_add_antiFixedProj_apply h2 (Rg JMinus)
    have hPmA : σ.antiFixedProj h2 AMinus = 0 :=
      σ.antiFixedProj_apply_of_mem_fixedSubalgebra h2 hAM
    have hPmJeq : σ.antiFixedProj h2 (((1 : Module.End 𝕜 𝔤) - η • Rg) JMinus) =
        σ.antiFixedProj h2 jMinus := by
      rw [hJeq, map_add, hPmA, add_zero]
    simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply,
      map_sub, map_smul, hPmJ] at hPmJeq
    have hPhRg : η • σ.fixedProj h2 (Rg JMinus) - η • Rg JMinus =
        -(η • σ.antiFixedProj h2 (Rg JMinus)) := by
      conv_lhs => arg 2; arg 2; rw [← hRgSum]
      simp only [smul_add]; abel
    change JMinus + η • σ.fixedProj h2 (Rg JMinus) - η • Rg JMinus = σ.antiFixedProj h2 jMinus
    calc
      JMinus + η • σ.fixedProj h2 (Rg JMinus) - η • Rg JMinus
          = JMinus + (η • σ.fixedProj h2 (Rg JMinus) - η • Rg JMinus) := by abel
      _ = JMinus - η • σ.antiFixedProj h2 (Rg JMinus) := by rw [hPhRg]; abel
      _ = σ.antiFixedProj h2 jMinus := hPmJeq
  have hYX : Y = X := hInj (hYX_eq.trans hX.symm)
  have hJX : JMinus = σ.antiFixedProj h2 X := by rw [← hPmY, hYX]
  obtain ⟨_, _, _, hκeq⟩ := ybSymm_gauge_elimination hσ hκσ η Rg hX
  exact ⟨hJmem, hJX, fun APlus hAP ↦ hJX ▸ hκeq APlus hAP⟩

/-- **Repaired Delduc–Magro–Vicedo YB-$G/H$ Lax integrability**: when $R_g$ solves `IsMYBE cSq Rg`
and $\mu \neq 0$ satisfies $\mu^2 = 1 - \eta^2 c^2$, under the symmetric decomposition $\mathfrak{g}
= \mathfrak{h} \oplus \mathfrak{m}$ the Maurer–Cartan flatness of the deformed currents $(j_+, j_-)$
together with the YB-$G/H$ equation of motion $D_+^B K_- + D_-^B K_+ = 0$ is equivalent to zero
curvature of the repaired Lax pair `(ybSymmDMVLaxPlus z μ BPlus KPlus, ybSymmDMVLaxMinus z μ
BMinus KMinus)` for all spectral parameters $z \neq \pm 1$. -/
theorem ybSymm_dmvLax_flat_iff {σ : 𝔤 ≃ₗ⁅𝕜⁆ 𝔤} (hσ : σ.IsInvolutive)
    {η cSq μ : 𝕜} (hμ : μ ^ 2 = 1 - η ^ 2 * cSq) (hμ_ne : μ ≠ 0)
    {Rg : Module.End 𝕜 𝔤} (hRg : LinearMap.IsMYBE (LieAlgebra.lieBracket 𝕜 𝔤) cSq Rg)
    {dBPlusMinus dBMinusPlus dKPlusMinus dKMinusPlus BPlus BMinus KPlus KMinus : 𝔤}
    (hdB1 : dBPlusMinus ∈ σ.toLieHom.fixedSubalgebra)
    (hdB2 : dBMinusPlus ∈ σ.toLieHom.fixedSubalgebra)
    (hB1 : BPlus ∈ σ.toLieHom.fixedSubalgebra) (hB2 : BMinus ∈ σ.toLieHom.fixedSubalgebra)
    (hdK1 : dKPlusMinus ∈ σ.antiFixedSubmodule) (hdK2 : dKMinusPlus ∈ σ.antiFixedSubmodule)
    (hK1 : KPlus ∈ σ.antiFixedSubmodule) (hK2 : KMinus ∈ σ.antiFixedSubmodule)
    (hEOM : (dKPlusMinus + ⁅BPlus, KMinus⁆) + (dKMinusPlus + ⁅BMinus, KPlus⁆) = 0) :
    let jPlus : 𝔤 := BPlus + KPlus + η • Rg KPlus
    let jMinus : 𝔤 := BMinus + KMinus - η • Rg KMinus
    let djPlusMinus : 𝔤 := dBPlusMinus + dKPlusMinus -
      η • (Rg dKPlusMinus + Rg ⁅jPlus, KMinus⁆ - ⁅jPlus, Rg KMinus⁆)
    let djMinusPlus : 𝔤 := dBMinusPlus + dKMinusPlus +
      η • (Rg dKMinusPlus + Rg ⁅jMinus, KPlus⁆ - ⁅jMinus, Rg KPlus⁆)
    IsMaurerCartanFlat djPlusMinus djMinusPlus jPlus jMinus ↔
      ∀ z : 𝕜, z ≠ 1 → z ≠ -1 →
        mcZeroCurvature (dBPlusMinus + ((1 - z) / (1 + z)) • (μ • dKPlusMinus))
          (dBMinusPlus + ((1 + z) / (1 - z)) • (μ • dKMinusPlus))
          (ybSymmDMVLaxPlus z μ BPlus KPlus) (ybSymmDMVLaxMinus z μ BMinus KMinus) = 0 := by
  intro jPlus jMinus djPlusMinus djMinusPlus
  have h2 : IsUnit (2 : 𝕜) := Ne.isUnit (by norm_num)
  have hsymm := hσ.isSymmetricDecomposition h2
  have hdisj := Submodule.disjoint_def.mp (σ.disjoint_fixedSubalgebra_antiFixedSubmodule h2)
  have hYB : LinearMap.yangBaxterOp (LieAlgebra.lieBracket 𝕜 𝔤) Rg KPlus KMinus -
      cSq • ⁅KPlus, KMinus⁆ = 0 := by
    rw [LinearMap.isMYBE_def] at hRg
    rw [hRg KPlus KMinus, LieAlgebra.lieBracket_apply, sub_self]
  have hmc_eq : mcZeroCurvature djPlusMinus djMinusPlus jPlus jMinus =
      (dBPlusMinus - dBMinusPlus + ⁅BPlus, BMinus⁆ + ⁅μ • KPlus, μ • KMinus⁆) +
        ((dKPlusMinus + ⁅BPlus, KMinus⁆) - (dKMinusPlus + ⁅BMinus, KPlus⁆)) := by
    rw [ybSymm_mcCurvature_identity η cSq Rg, hEOM, map_zero, smul_zero, sub_zero, hYB, smul_zero,
      sub_zero, ← hμ, pow_two, smul_lie, lie_smul, smul_smul]
  rw [isMaurerCartanFlat_def, hmc_eq]
  change _ = 0 ↔ ∀ z : 𝕜, z ≠ 1 → z ≠ -1 →
    mcZeroCurvature (dBPlusMinus + ((1 - z) / (1 + z)) • (μ • dKPlusMinus))
      (dBMinusPlus + ((1 + z) / (1 - z)) • (μ • dKMinusPlus))
      (symmLaxPlus z BPlus (μ • KPlus)) (symmLaxMinus z BMinus (μ • KMinus)) = 0
  rw [symmLax_lightCone_flat_iff hσ hdB1 hdB2 hB1 hB2
    (σ.antiFixedSubmodule.smul_mem μ hdK1) (σ.antiFixedSubmodule.smul_mem μ hdK2)
    (σ.antiFixedSubmodule.smul_mem μ hK1) (σ.antiFixedSubmodule.smul_mem μ hK2)]
  have hH_mem : dBPlusMinus - dBMinusPlus + ⁅BPlus, BMinus⁆ + ⁅μ • KPlus, μ • KMinus⁆ ∈
      σ.toLieHom.fixedSubalgebra.toSubmodule :=
    add_mem (add_mem (sub_mem hdB1 hdB2) (σ.toLieHom.fixedSubalgebra.lie_mem hB1 hB2))
      (hsymm.lie_mem_left (σ.antiFixedSubmodule.smul_mem μ hK1)
        (σ.antiFixedSubmodule.smul_mem μ hK2))
  have hM_mem : (dKPlusMinus + ⁅BPlus, KMinus⁆) - (dKMinusPlus + ⁅BMinus, KPlus⁆) ∈
      σ.antiFixedSubmodule :=
    sub_mem (add_mem hdK1 (hsymm.lie_mem_right hB1 hK2))
      (add_mem hdK2 (hsymm.lie_mem_right hB2 hK1))
  constructor
  · intro hsum
    have hH0 : dBPlusMinus - dBMinusPlus + ⁅BPlus, BMinus⁆ + ⁅μ • KPlus, μ • KMinus⁆ = 0 :=
      hdisj _ hH_mem ((eq_neg_of_add_eq_zero_left hsum).symm ▸ neg_mem hM_mem)
    rw [hH0, zero_add] at hsum
    have hD1 : dKPlusMinus + ⁅BPlus, KMinus⁆ = 0 := by
      have h2sum : (2 : 𝕜) • (dKPlusMinus + ⁅BPlus, KMinus⁆) = 0 := by
        calc
          (2 : 𝕜) • (dKPlusMinus + ⁅BPlus, KMinus⁆)
              = ((dKPlusMinus + ⁅BPlus, KMinus⁆) + (dKMinusPlus + ⁅BMinus, KPlus⁆)) +
                  ((dKPlusMinus + ⁅BPlus, KMinus⁆) - (dKMinusPlus + ⁅BMinus, KPlus⁆)) := by
                module
          _ = 0 := by rw [hEOM, hsum, add_zero]
      exact (smul_eq_zero.mp h2sum).resolve_left (by norm_num)
    have hD2 : dKMinusPlus + ⁅BMinus, KPlus⁆ = 0 := by
      have hh := hEOM; rw [hD1, zero_add] at hh; exact hh
    have hM1 : μ • dKPlusMinus + ⁅BPlus, μ • KMinus⁆ = 0 := by
      rw [lie_smul, ← smul_add, hD1, smul_zero]
    have hM2 : μ • dKMinusPlus + ⁅BMinus, μ • KPlus⁆ = 0 := by
      rw [lie_smul, ← smul_add, hD2, smul_zero]
    exact ⟨hH0, hM1, hM2⟩
  · rintro ⟨hH0, hM1, hM2⟩
    have hD1 : dKPlusMinus + ⁅BPlus, KMinus⁆ = 0 := by
      rw [lie_smul, ← smul_add, smul_eq_zero] at hM1; exact hM1.resolve_left hμ_ne
    have hD2 : dKMinusPlus + ⁅BMinus, KPlus⁆ = 0 := by
      rw [lie_smul, ← smul_add, smul_eq_zero] at hM2; exact hM2.resolve_left hμ_ne
    rw [hH0, hD1, hD2, sub_self, add_zero]

end CharZero

/-- Specialization of $\mu^2 = 1 - \eta^2 c^2$ to the non-split compact regime $\eta = i\kappa$,
$c^2 = -1$ over $\mathbb{C}$: $\mu = \sqrt{1 - \kappa^2}$ satisfies $\mu^2 = 1 - \eta^2 c^2$ and
$\mu \neq 0$ whenever $|\kappa| < 1$. -/
theorem nonSplit_laxScale_sq {κ : ℝ} (hκ : |κ| < 1) :
    (Real.sqrt (1 - κ ^ 2) : ℂ) ^ 2 = 1 - (Complex.I * (κ : ℂ)) ^ 2 * (-1) ∧
      (Real.sqrt (1 - κ ^ 2) : ℂ) ≠ 0 := by
  have hpos : 0 < 1 - κ ^ 2 := by nlinarith [abs_lt.mp hκ]
  constructor
  · have hr : Real.sqrt (1 - κ ^ 2) ^ 2 = 1 - κ ^ 2 := Real.sq_sqrt hpos.le
    calc
      (Real.sqrt (1 - κ ^ 2) : ℂ) ^ 2 = ((Real.sqrt (1 - κ ^ 2) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      _ = ((1 - κ ^ 2 : ℝ) : ℂ) := by rw [hr]
      _ = 1 - (Complex.I * (κ : ℂ)) ^ 2 * (-1) := by
        push_cast; rw [mul_pow, Complex.I_sq]; ring
  · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)

end YangBaxterSymmetricSpaceField

section YangBaxterSymmetricSpace

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- Positive light-cone component $L_+(z) = A_+ + \frac{\sqrt{1 - \kappa^2}}{1 - z} J_+$ of the
Yang–Baxter deformed $G/H$ symmetric-space Lax connection. -/
noncomputable def ybSymmLaxPlus (z κ : ℝ) (APlus JPlus : 𝔤) : 𝔤 :=
  APlus + (Real.sqrt (1 - κ ^ 2) / (1 - z)) • JPlus

theorem ybSymmLaxPlus_def (z κ : ℝ) : ybSymmLaxPlus (𝔤 := 𝔤) z κ =
    fun APlus JPlus ↦ APlus + (Real.sqrt (1 - κ ^ 2) / (1 - z)) • JPlus := by rfl

@[simp] theorem ybSymmLaxPlus_apply (z κ : ℝ) (APlus JPlus : 𝔤) :
    ybSymmLaxPlus z κ APlus JPlus = APlus + (Real.sqrt (1 - κ ^ 2) / (1 - z)) • JPlus := by rfl

/-- Negative light-cone component $L_-(z) = A_- + \frac{\sqrt{1 - \kappa^2}}{1 + z} J_-$ of the
Yang–Baxter deformed $G/H$ symmetric-space Lax connection. -/
noncomputable def ybSymmLaxMinus (z κ : ℝ) (AMinus JMinus : 𝔤) : 𝔤 :=
  AMinus + (Real.sqrt (1 - κ ^ 2) / (1 + z)) • JMinus

theorem ybSymmLaxMinus_def (z κ : ℝ) : ybSymmLaxMinus (𝔤 := 𝔤) z κ =
    fun AMinus JMinus ↦ AMinus + (Real.sqrt (1 - κ ^ 2) / (1 + z)) • JMinus := by rfl

@[simp] theorem ybSymmLaxMinus_apply (z κ : ℝ) (AMinus JMinus : 𝔤) :
    ybSymmLaxMinus z κ AMinus JMinus = AMinus + (Real.sqrt (1 - κ ^ 2) / (1 + z)) • JMinus := by
  rfl

/-- At the UV fixed points $\kappa = \pm 1$, the YB-$G/H$ Lax connection reduces to the pure
$\mathfrak{h}$-gauge connection $(A_+, A_-)$. -/
theorem ybSymmLax_at_uv_fixed_point (z : ℝ) (APlus JPlus AMinus JMinus : 𝔤) :
    ybSymmLaxPlus z 1 APlus JPlus = APlus ∧
      ybSymmLaxMinus z 1 AMinus JMinus = AMinus ∧
      ybSymmLaxPlus z (-1) APlus JPlus = APlus ∧
      ybSymmLaxMinus z (-1) AMinus JMinus = AMinus := by simp

/-- Running Yang–Baxter deformation parameter $\kappa(t) = -\tanh(C \hbar t)$ solving the 1-loop
symmetric-space RG equation $\frac{d\kappa}{dt} = C \hbar (\kappa^2 - 1)$. -/
noncomputable def kappaRG (C hbar t : ℝ) : ℝ := -Real.tanh (C * hbar * t)

theorem kappaRG_def : kappaRG = fun C hbar t : ℝ ↦ -Real.tanh (C * hbar * t) := by rfl

@[simp] theorem kappaRG_apply (C hbar t : ℝ) : kappaRG C hbar t = -Real.tanh (C * hbar * t) := by
  rfl

/-- Strict bound $|\kappa(t)| < 1$ along the entire 1-loop RG trajectory, and hyperbolic-secant
evaluation $\sqrt{1 - \kappa(t)^2} = (\cosh(C \hbar t))^{-1}$ of the Lax prefactor. -/
theorem sqrt_one_sub_kappaRG_sq (C hbar t : ℝ) :
    |kappaRG C hbar t| < 1 ∧
      Real.sqrt (1 - kappaRG C hbar t ^ 2) = (Real.cosh (C * hbar * t))⁻¹ :=
  ⟨by rw [kappaRG_apply, abs_neg, abs_lt]; exact ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩,
    by rw [kappaRG_apply, neg_sq, Real.sqrt_one_sub_tanh_sq]⟩

/-- Pointwise derivative `HasDerivAt` of $\kappa(t) = -\tanh(C \hbar t)$ solving
$\dot{\kappa} = C \hbar (\kappa^2 - 1)$. -/
theorem hasDerivAt_kappaRG (C hbar t : ℝ) :
    HasDerivAt (kappaRG C hbar) (C * hbar * (kappaRG C hbar t ^ 2 - 1)) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ C * hbar * s) (C * hbar * 1) t :=
    (hasDerivAt_id t).const_mul (C * hbar)
  rw [mul_one] at hinner
  have htanh : HasDerivAt (fun s : ℝ ↦ -Real.tanh (C * hbar * s))
      (-((1 / Real.cosh (C * hbar * t) ^ 2) * (C * hbar))) t :=
    ((Real.hasDerivAt_tanh (C * hbar * t)).comp t hinner).neg
  have hkap : kappaRG C hbar = fun s : ℝ ↦ -Real.tanh (C * hbar * s) :=
    funext fun s ↦ kappaRG_apply C hbar s
  have hval : C * hbar * (kappaRG C hbar t ^ 2 - 1) =
      -((1 / Real.cosh (C * hbar * t) ^ 2) * (C * hbar)) := by
    rw [kappaRG_apply, neg_sq, ← Real.one_sub_tanh_sq (C * hbar * t)]; ring
  rw [hval, hkap]; exact htanh

/-- **1-loop YB-$G/H$ RG ODE**: $\frac{d\kappa}{dt} = C \hbar (\kappa(t)^2 - 1)$ for all
$C, \hbar, t \in \mathbb{R}$. -/
theorem deriv_kappaRG (C hbar t : ℝ) :
    deriv (kappaRG C hbar) t = C * hbar * (kappaRG C hbar t ^ 2 - 1) :=
  (hasDerivAt_kappaRG C hbar t).deriv

/-- Exact ultraviolet exponential expansion
$\kappa(t) = 1 - \frac{2 e^{2 C \hbar t}}{1 + e^{2 C \hbar t}}$ around the UV fixed point
$\kappa \to 1$ as $t \to -\infty$. -/
theorem kappaRG_eq_one_sub_exp (C hbar t : ℝ) :
    kappaRG C hbar t =
      1 - 2 * Real.exp (2 * C * hbar * t) / (1 + Real.exp (2 * C * hbar * t)) := by
  set x : ℝ := C * hbar * t
  have hx : 2 * C * hbar * t = 2 * x := by ring
  have hexp_pos : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hden_pos : Real.exp x + Real.exp (-x) ≠ 0 :=
    (add_pos (Real.exp_pos x) (Real.exp_pos (-x))).ne'
  have hden2_pos : 1 + Real.exp (2 * x) ≠ 0 := by linarith [Real.exp_pos (2 * x)]
  have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
  rw [kappaRG_apply, hx, Real.tanh_eq, Real.exp_neg]; field_simp; rw [h2x]; ring

/-- Ultraviolet fixed-point limit $\kappa(t) \to 1$ as $t \to -\infty$ when $C \hbar > 0$. -/
theorem tendsto_kappaRG_atBot {C hbar : ℝ} (hCh : 0 < C * hbar) :
    Filter.Tendsto (kappaRG C hbar) Filter.atBot (nhds 1) := by
  have hlin : Filter.Tendsto (fun t : ℝ ↦ C * hbar * t) Filter.atBot Filter.atBot :=
    Filter.Tendsto.const_mul_atBot hCh Filter.tendsto_id
  have ht := (Real.tendsto_tanh_atBot.comp hlin).neg
  rw [neg_neg] at ht
  exact ht.congr fun t ↦ (kappaRG_apply C hbar t).symm

/-- Non-deformed $\hbar \to 0$ scaling limit at fixed $t$: while $\kappa(t) \to 0$, the action
prefactor $\kappa(t) / \hbar$ converges to $-C t$. -/
theorem tendsto_kappaRG_div_hbar (C t : ℝ) :
    Filter.Tendsto (fun hbar : ℝ ↦ kappaRG C hbar t / hbar) (nhdsWithin 0 {0}ᶜ)
      (nhds (-C * t)) := by
  have hinner : HasDerivAt (fun hbar : ℝ ↦ C * hbar * t) (C * t) 0 := by
    have h1 : HasDerivAt (fun hbar : ℝ ↦ (C * t) * hbar) ((C * t) * 1) 0 :=
      (hasDerivAt_id 0).const_mul (C * t)
    have hfun : (fun hbar : ℝ ↦ (C * t) * hbar) = fun hbar : ℝ ↦ C * hbar * t :=
      funext fun hbar ↦ by ring
    rw [hfun, mul_one] at h1; exact h1
  have hd : HasDerivAt (fun hbar : ℝ ↦ kappaRG C hbar t) (-C * t) 0 := by
    have ht := ((Real.hasDerivAt_tanh (C * 0 * t)).comp 0 hinner).neg
    have hval : -((1 / Real.cosh (C * 0 * t) ^ 2) * (C * t)) = -C * t := by
      simp only [mul_zero, zero_mul, Real.cosh_zero, one_pow, div_self one_ne_zero, one_mul]; ring
    have hfun : (-(Real.tanh ∘ fun hbar : ℝ ↦ C * hbar * t)) = fun hbar : ℝ ↦ kappaRG C hbar t :=
      funext fun hbar ↦ (kappaRG_apply C hbar t).symm
    rw [hval, hfun] at ht; exact ht
  refine hd.tendsto_slope_zero.congr fun hbar ↦ ?_
  simp [smul_eq_mul, div_eq_inv_mul]

end YangBaxterSymmetricSpace

end Papers.arxiv_2505_22589

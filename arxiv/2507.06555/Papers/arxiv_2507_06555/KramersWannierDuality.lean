module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoharu Kawana, "Landau theory for lattice
   higher gauge theory and Kramers-Wannier duality", arXiv:2507.06555 (v1),
   https://arxiv.org/abs/2507.06555. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2507_06555.GaugeTheory
public import Papers.arxiv_2507_06555.LatticeComplex

import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Kramers–Wannier Duality for Lattice Higher Gauge Theories

Formalizes Section 5.1 and Appendix C of Kawana (`arXiv:2507.06555v1`): finite abelian and
$\mathrm{U}(1)$ higher-gauge Kramers–Wannier duality on $\Lambda_D(L)$, $\mathbb{Z}_2$
self-duality (2D Ising, 4D gauge), and 3D Villain Poisson resummation and monopole-gas Gaussian
integration.
-/

public section
namespace Papers.arxiv_2507_06555
open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix RealInnerProductSpace

private lemma addChar_finset_sum {ι G H : Type*} [AddCommMonoid G] [CommMonoid H]
    (χ : AddChar G H) (s : Finset ι) (f : ι → G) : χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, χ.map_add_eq_mul, ih]
private lemma reindex_reindex {D L p q r : ℕ} (h1 : p = q) (h2 : q = r)
    (c : HypercubicCell D L p) : (c.reindex h1).reindex h2 = c.reindex (h1.trans h2) :=
  HypercubicCell.ext (by simp) (by simp)

/-! ### 1. Finite Abelian Boltzmann Fourier Transform -/
/-- Finite abelian Fourier transform $f(\chi) = |G|^{-1} \sum_{\theta \in G}
\chi(\theta)^* e^{-\beta F(\theta)}$. -/
noncomputable def boltzmannFourier {G : Type*} [AddCommGroup G] [Fintype G]
    (β : ℝ) (F : G → ℝ) (χ : AddChar G ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ θ : G, star (χ θ) * (Real.exp (-β * F θ) : ℂ)
lemma boltzmannFourier_def {G : Type*} [AddCommGroup G] [Fintype G] (β : ℝ) (F : G → ℝ)
    (χ : AddChar G ℂ) : boltzmannFourier β F χ =
      (Fintype.card G : ℂ)⁻¹ * ∑ θ : G, star (χ θ) * (Real.exp (-β * F θ) : ℂ) := by rfl
lemma boltzmannFourier_eq_sum_neg {G : Type*} [AddCommGroup G] [Fintype G] (β : ℝ) (F : G → ℝ)
    (χ : AddChar G ℂ) : boltzmannFourier β F χ =
      (Fintype.card G : ℂ)⁻¹ * ∑ θ : G, χ (-θ) * (Real.exp (-β * F θ) : ℂ) := by
  simp only [boltzmannFourier_def, Complex.star_def, ← AddChar.map_neg_eq_conj]
/-- Parity symmetry: if $F(-\theta) = F(\theta)$, then $f(-\chi) = f(\chi)$. -/
theorem boltzmannFourier_neg_eq {G : Type*} [AddCommGroup G] [Fintype G] (β : ℝ) {F : G → ℝ}
    (hF : ∀ θ, F (-θ) = F θ) (χ : AddChar G ℂ) :
    boltzmannFourier β F (-χ) = boltzmannFourier β F χ := by
  rw [boltzmannFourier_eq_sum_neg, boltzmannFourier_eq_sum_neg]
  exact congrArg _ (Fintype.sum_equiv (Equiv.neg G) _ _ fun θ ↦ by simp [hF θ])
/-- When $F$ is even, `boltzmannFourier β F χ` is real-valued (`im = 0`). -/
theorem boltzmannFourier_im_eq_zero {G : Type*} [AddCommGroup G] [Fintype G] (β : ℝ) {F : G → ℝ}
    (hF : ∀ θ, F (-θ) = F θ) (χ : AddChar G ℂ) : (boltzmannFourier β F χ).im = 0 := by
  rw [← Complex.conj_eq_iff_im]; conv_rhs => rw [← boltzmannFourier_neg_eq β hF χ]
  simp only [boltzmannFourier_eq_sum_neg, map_mul, map_inv₀, map_natCast, map_sum,
    Complex.conj_ofReal, AddChar.neg_apply]
  exact congrArg _ (sum_congr rfl fun θ _ ↦ by rw [← χ.map_neg_eq_conj, neg_neg])
/-- Finite abelian Fourier inversion $e^{-\beta F(\theta)} = \sum_\chi f(\chi)\chi(\theta)$. -/
theorem boltzmannFourier_inversion {G : Type*} [AddCommGroup G] [Fintype G]
    (β : ℝ) (F : G → ℝ) (θ : G) :
    ∑ χ : AddChar G ℂ, boltzmannFourier β F χ * χ θ = (Real.exp (-β * F θ) : ℂ) := by
  classical
  simp only [boltzmannFourier_eq_sum_neg, mul_sum, sum_mul]; rw [sum_comm]
  have h1 φ (χ : AddChar G ℂ) : (Fintype.card G : ℂ)⁻¹ * (χ (-φ) * (Real.exp (-β * F φ) : ℂ)) *
      χ θ = ((Fintype.card G : ℂ)⁻¹ * (Real.exp (-β * F φ) : ℂ)) * χ (θ - φ) := by
    rw [sub_eq_add_neg, χ.map_add_eq_mul]; ring
  simp_rw [h1, ← mul_sum, AddChar.sum_apply_eq_ite]
  rw [sum_eq_single θ (fun φ _ hne ↦ by simp [sub_ne_zero.mpr hne.symm]) (absurd (mem_univ θ) ·)]
  simp only [sub_self, ↓reduceIte]
  rw [mul_right_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-! ### 2. Dual Flatness, Poincaré Duality, and Gauged Dual Theory -/
/-- Dual cellular boundary operator $\Delta \alpha(c_0) = \sum_{c_1} \mathrm{Inc}(c_1, c_0)
\bullet \alpha(c_1)$. -/
def dualBdry {D L p : ℕ} [NeZero L] {M : Type*} [AddCommGroup M] :
    (HypercubicCell D L (p + 1) → M) →+ (HypercubicCell D L p → M) :=
  ⟨⟨fun α c₀ ↦ ∑ c₁, inc c₁ c₀ • α c₁, by ext; simp⟩,
    fun _ _ ↦ by ext; simp [smul_add, sum_add_distrib]⟩
@[simp] lemma dualBdry_apply {D L p : ℕ} [NeZero L] {M : Type*} [AddCommGroup M]
    (α : HypercubicCell D L (p + 1) → M) (c₀ : HypercubicCell D L p) :
    dualBdry α c₀ = ∑ c₁ : HypercubicCell D L (p + 1), inc c₁ c₀ • α c₁ := by rw [dualBdry]; rfl
private lemma prod_addChar_cobdry_eq {D L p : ℕ} [NeZero L] {G : Type*} [AddCommGroup G]
    (α : HypercubicCell D L (p + 1) → AddChar G ℂ) (θ : HypercubicCell D L p → G) :
    ∏ c₁ : HypercubicCell D L (p + 1), (α c₁) (cobdry θ c₁) =
      ∏ c₀ : HypercubicCell D L p, (dualBdry α c₀) (θ c₀) := by
  simp_rw [cobdry_apply, addChar_finset_sum, AddChar.map_zsmul_eq_zpow]; rw [prod_comm]
  exact prod_congr rfl fun c₀ _ ↦ by simp [dualBdry_apply, AddChar.sum_apply]
/-- Dual-chain representation of `finitePartitionFun` projecting onto `dualBdry α = 0`. -/
theorem finitePartitionFun_eq_dualBdry_zero {D L p : ℕ} [NeZero L]
    (G : Type*) [AddCommGroup G] [Fintype G] (β : ℝ) (F : G → ℝ) :
    (finitePartitionFun D L p G β F : ℂ) =
      ∑ α : { α : HypercubicCell D L (p + 1) → AddChar G ℂ // dualBdry α = 0 },
        ∏ c₁ : HypercubicCell D L (p + 1), boltzmannFourier β F (α.1 c₁) := by
  classical
  have hexp θ : (Real.exp (-finiteGaugeAction β F θ) : ℂ) = ∑ α : HypercubicCell D L (p + 1) →
      AddChar G ℂ, (∏ c₁, boltzmannFourier β F (α c₁)) * ∏ c₀, (dualBdry α c₀) (θ c₀) := by
    rw [finiteGaugeAction_def, ← neg_mul, mul_sum, Real.exp_sum, Complex.ofReal_prod]
    simp_rw [← boltzmannFourier_inversion β F]; rw [Fintype.prod_sum]
    exact sum_congr rfl fun α _ ↦ by rw [prod_mul_distrib, prod_addChar_cobdry_eq]
  have hθ α : (Fintype.card G : ℂ)⁻¹ ^ Fintype.card (HypercubicCell D L p) *
      ∑ θ : HypercubicCell D L p → G, (∏ c₁, boltzmannFourier β F (α c₁)) *
        ∏ c₀, (dualBdry α c₀) (θ c₀) =
      if dualBdry α = 0 then ∏ c₁, boltzmannFourier β F (α c₁) else 0 := by
    rw [← mul_sum, ← Fintype.prod_sum fun c₀ g ↦ (dualBdry α c₀) g]; simp_rw [AddChar.sum_eq_ite]
    split_ifs with h0
    · simp only [congrFun h0, Pi.zero_apply, ↓reduceIte, prod_const, card_univ]
      rw [mul_left_comm, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
        one_pow, mul_one]
    · obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp h0
      rw [prod_eq_zero (mem_univ c₀) (ite_eq_right_iff.mpr (absurd · hc₀)), mul_zero, mul_zero]
  rw [finitePartitionFun_def, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum]; simp_rw [hexp]; rw [sum_comm, mul_sum]
  simp_rw [hθ]; rw [← Fintype.sum_subtype_add_sum_subtype (fun α ↦ dualBdry α = 0),
    add_eq_left.mpr (sum_eq_zero fun α _ ↦ ite_eq_right_iff.mpr (absurd · α.2))]
  exact sum_congr rfl fun α _ ↦ by simp [α.2]
/-- Dual-lattice equivalence between primal $(p+1)$-cells and dual $((D - p - 2) + 1)$-cells. -/
def dualCellDual {D L p : ℕ} (hp2 : p + 2 ≤ D) :
    HypercubicCell D L (p + 1) ≃ HypercubicCell D L ((D - p - 2) + 1) :=
  ⟨fun c ↦ (dualCell (by omega) c).reindex (by omega),
   fun d ↦ (dualCell (by omega)).symm (d.reindex (by omega)),
   fun _ ↦ by dsimp; simp [reindex_reindex], fun _ ↦ by dsimp; simp [reindex_reindex]⟩
@[simp] lemma dualCellDual_apply {D L p : ℕ} (hp2 : p + 2 ≤ D) (c : HypercubicCell D L (p + 1)) :
    dualCellDual hp2 c = (dualCell (by omega) c).reindex (by omega) := by rfl
@[simp] lemma dualCellDual_symm_apply {D L p : ℕ} (hp2 : p + 2 ≤ D)
    (d : HypercubicCell D L ((D - p - 2) + 1)) :
    (dualCellDual hp2).symm d = (dualCell (by omega)).symm (d.reindex (by omega)) := by rfl
/-- Poincaré dual cochain map sending $(p+1)$-chains $\alpha$ to dual $(D - p - 1)$-cochains. -/
def dualCochain {D L p : ℕ} (hp : p + 1 ≤ D) {M : Type*} [AddCommGroup M] :
    (HypercubicCell D L (p + 1) → M) ≃+ (HypercubicCell D L (D - (p + 1)) → M) :=
  ⟨⟨fun α d ↦ orientSign ((dualCell hp).symm d).dirs • α ((dualCell hp).symm d),
    fun u c₁ ↦ orientSign c₁.dirs • u (dualCell hp c₁),
    fun _ ↦ by ext _; simp [smul_smul, orientSign_sq],
    fun _ ↦ by ext _; simp [smul_smul, orientSign_sq]⟩, fun _ _ ↦ by ext _; simp [smul_add]⟩
@[simp] lemma dualCochain_apply {D L p : ℕ} (hp : p + 1 ≤ D) {M : Type*} [AddCommGroup M]
    (α : HypercubicCell D L (p + 1) → M) (d : HypercubicCell D L (D - (p + 1))) :
    dualCochain hp α d =
      orientSign ((dualCell hp).symm d).dirs • α ((dualCell hp).symm d) := by rfl
@[simp] lemma dualCochain_symm_apply {D L p : ℕ} (hp : p + 1 ≤ D) {M : Type*} [AddCommGroup M]
    (u : HypercubicCell D L (D - (p + 1)) → M) (c₁ : HypercubicCell D L (p + 1)) :
    (dualCochain hp).symm u c₁ = orientSign c₁.dirs • u (dualCell hp c₁) := by rfl
/-- Under Poincaré duality, the dual coboundary equals `orientSign` times `dualBdry`. -/
theorem cobdry_dualCochain_reindex {D L p : ℕ} [NeZero L] (hp : p + 1 ≤ D)
    {M : Type*} [AddCommGroup M] (α : HypercubicCell D L (p + 1) → M)
    (c₀ : HypercubicCell D L p) :
    cobdry (dualCochain hp α) ((dualCell (by omega) c₀).reindex (by omega)) =
      orientSign c₀.dirs • dualBdry α c₀ := by
  rw [cobdry_apply, dualBdry_apply, smul_sum]
  refine Fintype.sum_equiv (dualCell hp).symm _ _ fun d ↦ ?_
  have hinc := dualCell_inc hp ((dualCell hp).symm d) c₀; rw [Equiv.apply_symm_apply] at hinc
  rw [dualCochain_apply, smul_smul, smul_smul]; congr 1
  have hc := orientSign_sq c₀.dirs; have hd := orientSign_sq ((dualCell hp).symm d).dirs
  linear_combination -(inc ((dualCell (by omega) c₀).reindex (by omega)) d *
    orientSign ((dualCell hp).symm d).dirs) * hc - orientSign c₀.dirs * orientSign
    ((dualCell hp).symm d).dirs * hinc + orientSign c₀.dirs * inc ((dualCell hp).symm d) c₀ * hd
/-- Poincaré duality equates `cobdry (dualCochain hp α) = 0` with `dualBdry α = 0`. -/
theorem cobdry_dualCochain_eq_zero_iff {D L p : ℕ} [NeZero L] (hp : p + 1 ≤ D)
    {M : Type*} [AddCommGroup M] (α : HypercubicCell D L (p + 1) → M) :
    cobdry (dualCochain hp α) = 0 ↔ dualBdry α = 0 := by
  refine ⟨fun h ↦ funext fun c₀ ↦ ?_, fun h ↦ funext fun d₀ ↦ ?_⟩
  · simpa only [cobdry_dualCochain_reindex, Pi.zero_apply, smul_smul, orientSign_sq, one_smul,
      smul_zero] using congrArg (orientSign c₀.dirs • ·)
        (congrFun h ((dualCell (by omega) c₀).reindex (by omega)))
  · have hd0 : (dualCell (by omega : p ≤ D) ((dualCell (by omega : p ≤ D)).symm
      (d₀.reindex (by omega)))).reindex (by omega) = d₀ := by simp [reindex_reindex]
    conv_lhs => rw [← hd0, cobdry_dualCochain_reindex]
    simp [congrFun h]
/-- Gauge-invariant weight of the dual $(q+1)$-form field `U_hat` coupled to `M_hat`. -/
def gaugedDualWeight {D L q : ℕ} [NeZero L] {H : Type*} [AddCommGroup H]
    (w : HypercubicCell D L (q + 1) → H → ℂ) (M_hat : HypercubicCell D L q → H)
    (U_hat : HypercubicCell D L (q + 1) → H) : ℂ := ∏ d, w d (U_hat d + cobdry M_hat d)
lemma gaugedDualWeight_def {D L q : ℕ} [NeZero L] {H : Type*} [AddCommGroup H]
    (w : HypercubicCell D L (q + 1) → H → ℂ) (M_hat : HypercubicCell D L q → H)
    (U_hat : HypercubicCell D L (q + 1) → H) : gaugedDualWeight w M_hat U_hat =
      ∏ d : HypercubicCell D L (q + 1), w d (U_hat d + cobdry M_hat d) := by rfl
/-- Strict gauge invariance under $\widehat{M} \mapsto \widehat{M} + g$,
$\widehat{U} \mapsto \widehat{U} - \nabla g$. -/
@[simp] theorem gaugedDualWeight_gaugeTransform {D L q : ℕ} [NeZero L] {H : Type*}
    [AddCommGroup H] (w : HypercubicCell D L (q + 1) → H → ℂ)
    (g M_hat : HypercubicCell D L q → H) (U_hat : HypercubicCell D L (q + 1) → H) :
    gaugedDualWeight w (M_hat + g) (U_hat - cobdry g) = gaugedDualWeight w M_hat U_hat := by
  simp only [gaugedDualWeight_def]
  exact prod_congr rfl fun d _ ↦ by congr 1; simp only [map_add, Pi.sub_apply, Pi.add_apply]; abel
theorem cobdry_sub_cobdry_eq_zero_iff {D L q : ℕ} [NeZero L] {H : Type*} [AddCommGroup H]
    (U_hat : HypercubicCell D L (q + 1) → H) (g : HypercubicCell D L q → H) :
    cobdry (U_hat - cobdry g) = 0 ↔ cobdry U_hat = 0 := by simp [map_sub, cobdry_cobdry_eq_zero]
/-- Normalized partition function $Z_{/H}^{(q)}$ of the gauged dual $q$-form theory. -/
noncomputable def gaugedDualPartitionFun (D L q : ℕ) [NeZero L] (H : Type*) [AddCommGroup H]
    [Fintype H] (w : HypercubicCell D L (q + 1) → H → ℂ) : ℂ := ((Fintype.card H : ℂ)⁻¹ ^
  Fintype.card (HypercubicCell D L q)) * ∑ M_hat, ∑' U_hat : { U : HypercubicCell D L (q + 1) → H
    // cobdry U = 0 }, gaugedDualWeight w M_hat U_hat.1
lemma gaugedDualPartitionFun_def (D L q : ℕ) [NeZero L] (H : Type*) [AddCommGroup H] [Fintype H]
    (w : HypercubicCell D L (q + 1) → H → ℂ) : gaugedDualPartitionFun D L q H w =
      ((Fintype.card H : ℂ)⁻¹ ^ Fintype.card (HypercubicCell D L q)) *
        ∑ M_hat : HypercubicCell D L q → H, ∑' U_hat : { U_hat : HypercubicCell D L (q + 1) → H
          // cobdry U_hat = 0 }, gaugedDualWeight w M_hat U_hat.1 := by rfl
/-- Unitary gauge fixing eliminates the redundant $q$-form field $\widehat{M}$. -/
theorem gaugedDualPartitionFun_eq_sum_flat (D L q : ℕ) [NeZero L] (H : Type*) [AddCommGroup H]
    [Fintype H] (w : HypercubicCell D L (q + 1) → H → ℂ) : gaugedDualPartitionFun D L q H w =
      ∑' U_hat : { U_hat : HypercubicCell D L (q + 1) → H // cobdry U_hat = 0 },
        ∏ d : HypercubicCell D L (q + 1), w d (U_hat.1 d) := by
  classical
  let S := { U : HypercubicCell D L (q + 1) → H // cobdry U = 0 }
  have hM M_hat : (∑' U : S, gaugedDualWeight w M_hat U.1) = ∑' U : S, ∏ d, w d (U.1 d) := by
    let e : S ≃ S := ⟨fun U ↦ ⟨U.1 - cobdry M_hat, by simp [map_sub, cobdry_cobdry_eq_zero, U.2]⟩,
      fun U ↦ ⟨U.1 + cobdry M_hat, by simp [map_add, cobdry_cobdry_eq_zero, U.2]⟩,
      fun _ ↦ Subtype.ext (sub_add_cancel _ _), fun _ ↦ Subtype.ext (add_sub_cancel_right _ _)⟩
    rw [← e.tsum_eq]; exact tsum_congr fun U ↦ by
      dsimp only [e, Equiv.coe_fn_mk]; simp [gaugedDualWeight_def]
  rw [gaugedDualPartitionFun_def]; dsimp only [S] at hM
  simp_rw [hM, sum_const, card_univ, Fintype.card_fun, nsmul_eq_mul, ← mul_assoc]; push_cast
  rw [← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_pow, one_mul]
private lemma cobdry_reindex_eq_zero_iff {D L q₁ q₂ : ℕ} [NeZero L] (hq : q₁ = q₂)
    {M : Type*} [AddCommGroup M] (u : HypercubicCell D L q₁ → M) :
    cobdry (fun d ↦ u (d.reindex hq.symm)) = 0 ↔ cobdry u = 0 := by subst hq; simp
/-- Exact Kramers–Wannier duality:
$Z_G^{(p)}(\beta) = Z_{/\widehat{G}}^{(D-p-2)}(\widehat{\beta})$. -/
theorem finitePartitionFun_eq_gaugedDual {D L p : ℕ} [NeZero L] (hp2 : p + 2 ≤ D)
    (G : Type*) [AddCommGroup G] [Fintype G] (β : ℝ) (F : G → ℝ) :
    (finitePartitionFun D L p G β F : ℂ) = gaugedDualPartitionFun D L (D - p - 2) (AddChar G ℂ)
      (fun d χ ↦ boltzmannFourier β F (orientSign ((dualCellDual hp2).symm d).dirs • χ)) := by
  classical
  rw [finitePartitionFun_eq_dualBdry_zero, gaugedDualPartitionFun_eq_sum_flat, tsum_fintype]
  obtain ⟨hp, hq⟩ : p + 1 ≤ D ∧ D - (p + 1) = (D - p - 2) + 1 := by omega
  let e : { α : HypercubicCell D L (p + 1) → AddChar G ℂ // dualBdry α = 0 } ≃
      { U_hat : HypercubicCell D L ((D - p - 2) + 1) → AddChar G ℂ // cobdry U_hat = 0 } :=
    ⟨fun α ↦ ⟨fun d ↦ dualCochain hp α.1 (d.reindex hq.symm),
        (cobdry_reindex_eq_zero_iff hq _).mpr ((cobdry_dualCochain_eq_zero_iff hp _).mpr α.2)⟩,
     fun U ↦ ⟨(dualCochain hp).symm (fun d ↦ U.1 (d.reindex hq)), (cobdry_dualCochain_eq_zero_iff
        hp _).mp (by rw [AddEquiv.apply_symm_apply]; exact
          (cobdry_reindex_eq_zero_iff hq.symm U.1).mpr U.2)⟩,
     fun _ ↦ Subtype.ext (by ext; simp [reindex_reindex, smul_smul, orientSign_sq]),
     fun _ ↦ Subtype.ext (by ext; simp [reindex_reindex, smul_smul, orientSign_sq])⟩
  refine Fintype.sum_equiv e _ _ fun α ↦ Fintype.prod_equiv (dualCellDual hp2) _ _ fun c₁ ↦ ?_
  simp [e, reindex_reindex, smul_smul, orientSign_sq]
/-- When $F(-\theta) = F(\theta)$, orientation signs drop out of the dual weight completely. -/
theorem finitePartitionFun_eq_gaugedDual_of_even {D L p : ℕ} [NeZero L] (hp2 : p + 2 ≤ D)
    (G : Type*) [AddCommGroup G] [Fintype G] (β : ℝ) {F : G → ℝ} (hF : ∀ θ, F (-θ) = F θ) :
    (finitePartitionFun D L p G β F : ℂ) = gaugedDualPartitionFun D L (D - p - 2) (AddChar G ℂ)
      (fun _ χ ↦ boltzmannFourier β F χ) := by
  rw [finitePartitionFun_eq_gaugedDual hp2 G β F]; congr 1; ext d χ
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp
      (orientSign_sq ((dualCellDual hp2).symm d).dirs) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    [rw [h, one_smul]; rw [h, neg_one_smul, boltzmannFourier_neg_eq β hF χ]]
/-- Topological invariance of the dual Wilson surface for flat $\nabla \widehat{U} = 0$. -/
theorem dualWilsonSurface_topological_of_cobdry_eq_zero {D L q : ℕ} [NeZero L] {G : Type*}
    [AddCommGroup G] [Finite G] {U_hat : HypercubicCell D L (q + 1) → AddChar G ℂ}
    (hU : cobdry U_hat = 0) (C : HypercubicCell D L (q + 1) → ℤ)
    (B : HypercubicCell D L (q + 2) → ℤ) (g : G) :
    wilsonSurface (fun d ↦ AddChar.circleEquivComplex.symm (U_hat d) g) (C + bdry B) =
      wilsonSurface (fun d ↦ AddChar.circleEquivComplex.symm (U_hat d) g) C := by
  let ψ : AddChar G Circle := ∑ d, bdry B d • AddChar.circleEquivComplex.symm (U_hat d)
  have hψ0 : ψ = 0 := AddChar.circleEquivComplex.injective (by
    simp only [ψ, map_sum, map_zsmul, AddEquiv.apply_symm_apply, map_zero]
    rw [← sum_smul_cobdry_eq_sum_bdry_smul, hU]; simp)
  rw [wilsonSurface_add, show wilsonSurface (fun d ↦ AddChar.circleEquivComplex.symm (U_hat d) g)
      (bdry B) = ψ g by simp [wilsonSurface_def, ψ, AddChar.sum_apply], hψ0]; simp
/-- Every flat dual connection $\nabla \widehat{U} = 0$ defines a `IsFlatCochain` for
`AddChar.doubleDualEquiv`. -/
theorem dualWilsonSurface_isFlatCochain {D L q : ℕ} [NeZero L] {G : Type*} [AddCommGroup G]
    [Finite G] {U_hat : HypercubicCell D L (q + 1) → AddChar G ℂ} (hU : cobdry U_hat = 0)
    (g : G) : IsFlatCochain fun d ↦ AddChar.circleEquivComplex.symm (U_hat d) g := by
  rw [isFlatCochain_iff]; intro c₂
  simpa only [zero_add, ← plaquette_def, wilsonSurface_zero] using
    dualWilsonSurface_topological_of_cobdry_eq_zero hU 0 (Pi.single c₂ 1) g
/-- Double-dual realization `AddChar.doubleDualEquiv` matching `dualWilsonSurface` in `ℂ`. -/
theorem dualWilsonSurface_doubleDual {D L q : ℕ} [NeZero L] {G : Type*} [AddCommGroup G]
    [Finite G] (U_hat : HypercubicCell D L (q + 1) → AddChar G ℂ)
    (C : HypercubicCell D L (q + 1) → ℤ) (g : G) :
    ((wilsonSurface (fun d ↦ AddChar.circleEquivComplex.symm (U_hat d) g) C : Circle) : ℂ) =
      ∏ d : HypercubicCell D L (q + 1), (AddChar.doubleDualEquiv g (U_hat d)) ^ C d := by
  rw [wilsonSurface_def]
  exact (map_prod Circle.coeHom _ univ).trans (prod_congr rfl fun d _ ↦ by rw [map_zpow]; rfl)

/-! ### 3. U(1) Finite-Volume Fourier Duality -/
/-- Fourier coefficient of the $\mathrm{U}(1)$ Boltzmann weight on $\mathbb{R}/2\pi\mathbb{Z}$. -/
noncomputable def u1BoltzmannFourier (β : ℝ) (F : AddCircle (2 * Real.pi) → ℝ) (n : ℤ) : ℂ :=
  @fourierCoeff (2 * Real.pi) ⟨by positivity⟩ ℂ _ _ (fun θ ↦ (Real.exp (-β * F θ) : ℂ)) n
lemma u1BoltzmannFourier_def (β : ℝ) (F : AddCircle (2 * Real.pi) → ℝ) (n : ℤ) :
    u1BoltzmannFourier β F n = @fourierCoeff (2 * Real.pi) ⟨by positivity⟩ ℂ _ _
      (fun θ ↦ (Real.exp (-β * F θ) : ℂ)) n := by rfl
/-- Orthogonality of circle Fourier modes on `AddCircle T`:
$\int_{\mathbb{R}/T\mathbb{Z}} e_n(\theta)\,d\mu_{\mathrm{Haar}}(\theta) = \delta_{n,0}$. -/
theorem integral_fourier_eq_ite {T : ℝ} [Fact (0 < T)] (n : ℤ) :
    ∫ θ : AddCircle T, fourier n θ ∂AddCircle.haarAddCircle = if n = 0 then 1 else 0 := by
  rw [show ∫ θ : AddCircle T, fourier n θ ∂AddCircle.haarAddCircle =
    fourierCoeff (fun _ : AddCircle T ↦ (1 : ℂ)) (-n) by simp [fourierCoeff, smul_eq_mul],
    fourierCoeff_const]; by_cases hn : n = 0 <;> simp [hn]
/-- Product-integral orthogonality projecting $\mathrm{U}(1)$ link integrals onto flat
$\mathbb{Z}$-valued $(p+1)$-chains `dualBdry α = 0`. -/
theorem integral_prod_fourier_cobdry {D L p : ℕ} [NeZero L]
    (α : HypercubicCell D L (p + 1) → ℤ) :
    ∫ θ : HypercubicCell D L p → AddCircle (2 * Real.pi),
        (∏ c₁ : HypercubicCell D L (p + 1), fourier (α c₁) (cobdry θ c₁))
          ∂u1LinkMeasure D L p = if dualBdry α = 0 then 1 else 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let φ : ℤ →+ AddChar (AddCircle (2 * Real.pi)) ℂ :=
    ⟨⟨TauCeti.fourierAddChar, by ext θ; simp⟩, fun _ _ ↦ by ext θ; simp⟩
  have hd c₀ : dualBdry (fun c₁ ↦ φ (α c₁)) c₀ = φ (dualBdry α c₀) := by
    simp only [dualBdry_apply, map_sum, map_zsmul]
  have hint θ : ∏ c₁, fourier (α c₁) (cobdry θ c₁) = ∏ c₀, fourier (dualBdry α c₀) (θ c₀) :=
    calc _ = ∏ c₁, (φ (α c₁)) (cobdry θ c₁) := prod_congr rfl fun _ _ ↦ by simp [φ]
      _ = ∏ c₀, (dualBdry (fun c₁ ↦ φ (α c₁)) c₀) (θ c₀) := prod_addChar_cobdry_eq _ θ
      _ = _ := prod_congr rfl fun _ _ ↦ by rw [hd]; exact TauCeti.fourierAddChar_apply _ _
  simp_rw [hint, u1LinkMeasure_def, integral_fintype_prod_eq_prod, integral_fourier_eq_ite]
  split_ifs with h0
  · simp [congrFun h0]
  · obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp h0
    exact prod_eq_zero (mem_univ c₀) (ite_eq_right_iff.mpr (absurd · hc₀))
/-- $\mathrm{U}(1)$ finite-volume Kramers–Wannier Fourier duality projecting `u1PartitionFun`
onto flat $\mathbb{Z}$-valued $(p+1)$-chains `dualBdry α = 0`. -/
theorem u1PartitionFun_eq_dualBdry_zero {D L p : ℕ} [NeZero L] (β : ℝ)
    {F : AddCircle (2 * Real.pi) → ℝ} (hF : Continuous F)
    (hsumm : Summable fun n : ℤ ↦ ‖u1BoltzmannFourier β F n‖) :
    (u1PartitionFun D L p β F : ℂ) =
      ∑' α : { α : HypercubicCell D L (p + 1) → ℤ // dualBdry α = 0 },
        ∏ c₁ : HypercubicCell D L (p + 1), u1BoltzmannFourier β F (α.1 c₁) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let c := u1BoltzmannFourier β F; let M := u1LinkMeasure D L p
  have hfour θ : (Real.exp (-β * F θ) : ℂ) = ∑' n : ℤ, c n * fourier n θ := by
    have hpt := (@has_pointwise_sum_fourier_series_of_summable (2 * Real.pi) _
      ⟨fun θ ↦ (Real.exp (-β * F θ) : ℂ), by fun_prop⟩ hsumm.of_norm θ).tsum_eq.symm
    change (Real.exp (-β * F θ) : ℂ) = ∑' n : ℤ, c n • fourier n θ at hpt; simpa using hpt
  let Φ (α : HypercubicCell D L (p + 1) → ℤ)
      (θ : HypercubicCell D L p → AddCircle (2 * Real.pi)) : ℂ :=
    (∏ c₁, c (α c₁)) * ∏ c₁, fourier (α c₁) (cobdry θ c₁)
  have hprod_tsum θ : (Real.exp (-finiteGaugeAction β F θ) : ℂ) = ∑' α, Φ α θ := by
    rw [finiteGaugeAction_def, ← neg_mul, mul_sum, Real.exp_sum, Complex.ofReal_prod]
    simp_rw [hfour]
    rw [TauCeti.prod_tsum_of_summable_norm fun _ ↦ hsumm.congr fun n ↦ by
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]]
    exact tsum_congr fun α ↦ prod_mul_distrib
  have hΦ_int α : Integrable (Φ α) M := Continuous.integrable_of_hasCompactSupport
    (continuous_const.mul (continuous_finsetProd _ fun c₁ _ ↦ (fourier (α c₁)).continuous.comp
      (by simp only [cobdry_apply]; fun_prop))) (.of_compactSpace _)
  have hc_summ := TauCeti.summable_norm_prod_of_summable_norm
    (f := fun (_ : HypercubicCell D L (p + 1)) n ↦ c n) (fun _ ↦ hsumm)
  have hs_full : Summable fun α ↦ if dualBdry α = 0 then ∏ c₁, c (α c₁) else 0 :=
    .of_norm_bounded hc_summ fun α ↦ by split_ifs <;> [exact le_rfl; (rw [norm_zero]; positivity)]
  rw [u1PartitionFun_def, show ((∫ θ, Real.exp (-finiteGaugeAction β F θ) ∂M : ℝ) : ℂ) =
    ∫ θ, (Real.exp (-finiteGaugeAction β F θ) : ℂ) ∂M from (integral_ofReal (𝕜 := ℂ)).symm]
  simp_rw [hprod_tsum]; rw [← integral_tsum_of_summable_integral_norm hΦ_int
    (hc_summ.congr fun α ↦ by simp [Φ, norm_prod, fourier_apply, Circle.norm_coe])]
  simp_rw [show ∀ α, ∫ θ, Φ α θ ∂M = if dualBdry α = 0 then ∏ c₁, c (α c₁) else 0 from
    fun α ↦ by
      dsimp only [Φ]; rw [integral_const_mul, integral_prod_fourier_cobdry]; split_ifs <;> simp]
  let S : Set (HypercubicCell D L (p + 1) → ℤ) := { α | dualBdry α = 0 }
  rw [← hs_full.tsum_subtype_add_tsum_subtype_compl S, show (∑' α : ↑Sᶜ, if dualBdry α.1 = 0 then
    ∏ c₁, c (α.1 c₁) else 0) = 0 from by
    rw [tsum_congr fun α ↦ ite_eq_right_iff.mpr (absurd · α.2), tsum_zero], add_zero]
  exact tsum_congr fun α ↦ ite_eq_left_iff.mpr (absurd α.2)

/-! ### 4. Z₂ Self-Duality (2D Ising, 4D Gauge Theory, General (D, p)) -/
/-- $\mathbb{Z}_2$ Ising/gauge interaction density $F(0) = -1$, $F(1) = 1$. -/
def z2Action (a : ZMod 2) : ℝ := if a = 0 then -1 else 1
lemma z2Action_def (a : ZMod 2) : z2Action a = if a = 0 then -1 else 1 := by rfl
@[simp] lemma z2Action_zero : z2Action 0 = -1 := by simp [z2Action_def]
@[simp] lemma z2Action_one : z2Action 1 = 1 := by simp [z2Action_def]
private lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
lemma z2Action_neg (a : ZMod 2) : z2Action (-a) = z2Action a := by fin_cases a <;> rfl
private lemma sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x, f x = f 0 + f 1 :=
  Fintype.sum_eq_add 0 1 (by decide) fun x ⟨_, _⟩ ↦ by fin_cases x <;> contradiction
/-- Nontrivial additive character of $\mathbb{Z}_2$. -/
noncomputable def z2NonTrivChar : AddChar (ZMod 2) ℂ := AddChar.zmodAddEquiv (1 : ZMod 2)
lemma z2NonTrivChar_zero : z2NonTrivChar 0 = 1 := z2NonTrivChar.map_zero_eq_one
@[simp] lemma z2NonTrivChar_one : z2NonTrivChar 1 = -1 := by
  rw [z2NonTrivChar, AddChar.zmodAddEquiv_apply]
  change ((AddChar.zmod 2 (1 : ℤ) (1 : ℤ) : Circle) : ℂ) = -1
  rw [AddChar.zmod_intCast]; simp only [Int.cast_one, mul_one, Nat.cast_ofNat]
  rw [show (2 * Real.pi * (1 / 2) : ℝ) = Real.pi by ring, Circle.coe_exp, Complex.exp_pi_mul_I]
lemma boltzmannFourier_z2Action_zero (β : ℝ) :
    boltzmannFourier β z2Action (AddChar.zmodAddEquiv 0) = (Real.cosh β : ℂ) := by
  rw [map_zero, boltzmannFourier_def, ZMod.card, sum_zmod_two, Real.cosh_eq]; simp; ring
lemma boltzmannFourier_z2Action_one (β : ℝ) :
    boltzmannFourier β z2Action (AddChar.zmodAddEquiv 1) = (Real.sinh β : ℂ) := by
  rw [boltzmannFourier_def, ZMod.card, sum_zmod_two, Real.sinh_eq]
  change (2 : ℂ)⁻¹ * (star (z2NonTrivChar 0) * _ + star (z2NonTrivChar 1) * _) = _; simp; ring
/-- Dual Kramers–Wannier coupling $\widehat{\beta} = \frac{1}{2}\log(\coth\beta)$. -/
noncomputable def z2DualCoupling (β : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (Real.cosh β / Real.sinh β)
lemma z2DualCoupling_def (β : ℝ) :
    z2DualCoupling β = (1 / 2 : ℝ) * Real.log (Real.cosh β / Real.sinh β) := by rfl
lemma z2DualCoupling_pos {β : ℝ} (hβ : 0 < β) : 0 < z2DualCoupling β :=
  mul_pos (by norm_num) (Real.log_pos ((one_lt_div (Real.sinh_pos_iff.mpr hβ)).mpr
    (Real.sinh_lt_cosh β)))
/-- Exact coupling relation $\sinh(2\beta)\sinh(2\widehat{\beta}) = 1$. -/
theorem z2DualCoupling_sinh_mul_sinh {β : ℝ} (hβ : 0 < β) :
    Real.sinh (2 * β) * Real.sinh (2 * z2DualCoupling β) = 1 := by
  have hs := Real.sinh_pos_iff.mpr hβ; have hc := Real.cosh_pos β
  rw [z2DualCoupling_def, show 2 * ((1 / 2 : ℝ) * Real.log (Real.cosh β / Real.sinh β)) =
      Real.log (Real.cosh β / Real.sinh β) by ring, Real.sinh_log (div_pos hc hs),
    Real.sinh_two_mul]
  have := Real.cosh_sq_sub_sinh_sq β; field_simp [hs.ne', hc.ne']; linarith
theorem z2DualCoupling_involutive {β : ℝ} (hβ : 0 < β) :
    z2DualCoupling (z2DualCoupling β) = β := by
  linarith [Real.sinh_injective ((eq_inv_of_mul_eq_one_right
    (z2DualCoupling_sinh_mul_sinh (z2DualCoupling_pos hβ))).trans
    (eq_inv_of_mul_eq_one_left (z2DualCoupling_sinh_mul_sinh hβ)).symm)]
/-- Self-dual critical coupling $\beta_c = \frac{1}{2}\log(1 + \sqrt{2})$. -/
noncomputable def z2CriticalCoupling : ℝ := (1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)
lemma z2CriticalCoupling_def :
    z2CriticalCoupling = (1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2) := by rfl
lemma z2CriticalCoupling_pos : 0 < z2CriticalCoupling :=
  mul_pos (by norm_num) (Real.log_pos (lt_add_of_pos_right 1 (Real.sqrt_pos.mpr zero_lt_two)))
/-- $\sinh(2\beta_c) = 1$ at the $\mathbb{Z}_2$ self-dual point. -/
theorem z2CriticalCoupling_sinh : Real.sinh (2 * z2CriticalCoupling) = 1 := by
  rw [z2CriticalCoupling_def, show 2 * ((1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)) =
      Real.log (1 + Real.sqrt 2) by ring, Real.sinh_log (by positivity)]
  have : (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = 1 := by nlinarith [Real.sq_sqrt zero_le_two]
  rw [(eq_inv_of_mul_eq_one_right this).symm]; ring
/-- Fixed-point characterization $\widehat{\beta} = \beta \iff \beta = \beta_c$ for `0 < β`. -/
theorem z2CriticalCoupling_eq {β : ℝ} (hβ : 0 < β) :
    z2DualCoupling β = β ↔ β = z2CriticalCoupling := by
  refine ⟨fun hfix ↦ ?_, fun h ↦ ?_⟩
  · have hmul := z2DualCoupling_sinh_mul_sinh hβ; rw [hfix, ← sq] at hmul
    have hs : Real.sinh (2 * β) = 1 := by nlinarith [Real.sinh_pos_iff.mpr (mul_pos two_pos hβ)]
    linarith [Real.sinh_injective (hs.trans z2CriticalCoupling_sinh.symm)]
  · subst h; have hmul := z2DualCoupling_sinh_mul_sinh z2CriticalCoupling_pos
    rw [z2CriticalCoupling_sinh, one_mul] at hmul
    linarith [Real.sinh_injective (hmul.trans z2CriticalCoupling_sinh.symm)]
private lemma boltzmannFourier_z2Action_eq {β : ℝ} (hβ : 0 < β) (a : ZMod 2) :
    boltzmannFourier β z2Action (AddChar.zmodAddEquiv a) = ((Real.sqrt (Real.sinh (2 * β) / 2) *
      Real.exp (-z2DualCoupling β * z2Action a) : ℝ) : ℂ) := by
  have hs := Real.sinh_pos_iff.mpr hβ; have hc := Real.cosh_pos β
  have h2 : Real.sinh (2 * β) / 2 = Real.sinh β * Real.cosh β := by rw [Real.sinh_two_mul]; ring
  have hexp1 : Real.exp (z2DualCoupling β) = Real.sqrt (Real.cosh β / Real.sinh β) := by
    rw [z2DualCoupling_def, mul_comm, Real.exp_mul, Real.exp_log (div_pos hc hs),
      ← Real.sqrt_eq_rpow]
  rcases z2_cases a with rfl | rfl
  · rw [boltzmannFourier_z2Action_zero, z2Action_zero, mul_neg, mul_one, neg_neg, hexp1, h2,
      ← Real.sqrt_mul (mul_pos hs hc).le, show Real.sinh β * Real.cosh β * (Real.cosh β /
        Real.sinh β) = Real.cosh β ^ 2 by field_simp [hs.ne'], Real.sqrt_sq hc.le]
  · rw [boltzmannFourier_z2Action_one, z2Action_one, mul_one, Real.exp_neg, hexp1, h2,
      ← Real.sqrt_inv, ← Real.sqrt_mul (mul_pos hs hc).le, show Real.sinh β * Real.cosh β *
        (Real.cosh β / Real.sinh β)⁻¹ = Real.sinh β ^ 2 by field_simp [hs.ne', hc.ne'],
      Real.sqrt_sq hs.le]
private lemma cobdry_comp_addEquiv {D L q : ℕ} [NeZero L] {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N) (u : HypercubicCell D L q → M) :
    cobdry (fun d ↦ e (u d)) = 0 ↔ cobdry u = 0 := by
  have h c₂ : cobdry (fun d ↦ e (u d)) c₂ = e (cobdry u c₂) := by simp [cobdry_apply]
  simp [funext_iff, h]
/-- Exact $\mathbb{Z}_2$ Kramers–Wannier duality for general `(D, p)` with `p + 2 ≤ D`. -/
theorem z2_kw_duality {D L p : ℕ} [NeZero L] (hp2 : p + 2 ≤ D) {β : ℝ} (hβ : 0 < β) :
    (finitePartitionFun D L p (ZMod 2) β z2Action : ℂ) = ((Real.sqrt (Real.sinh (2 * β) / 2)) ^
      Fintype.card (HypercubicCell D L (p + 1)) : ℂ) * gaugedDualPartitionFun D L (D - p - 2)
      (ZMod 2) (fun _ a ↦ (Real.exp (-z2DualCoupling β * z2Action a) : ℂ)) := by
  rw [finitePartitionFun_eq_gaugedDual_of_even hp2 (ZMod 2) β z2Action_neg,
    gaugedDualPartitionFun_eq_sum_flat, gaugedDualPartitionFun_eq_sum_flat]
  let e : { u : HypercubicCell D L ((D - p - 2) + 1) → ZMod 2 // cobdry u = 0 } ≃
      { U : HypercubicCell D L ((D - p - 2) + 1) → AddChar (ZMod 2) ℂ // cobdry U = 0 } :=
    ⟨fun u ↦ ⟨fun d ↦ AddChar.zmodAddEquiv (u.1 d), (cobdry_comp_addEquiv _ u.1).mpr u.2⟩,
     fun U ↦ ⟨fun d ↦ AddChar.zmodAddEquiv.symm (U.1 d), (cobdry_comp_addEquiv _ U.1).mpr U.2⟩,
     fun _ ↦ Subtype.ext (funext fun _ ↦ AddEquiv.symm_apply_apply _ _),
     fun _ ↦ Subtype.ext (funext fun _ ↦ AddEquiv.apply_symm_apply _ _)⟩
  rw [← e.tsum_eq, ← tsum_mul_left]; refine tsum_congr fun u ↦ ?_; dsimp only [e, Equiv.coe_fn_mk]
  simp_rw [boltzmannFourier_z2Action_eq hβ, Complex.ofReal_mul, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_congr (dualCellDual hp2)]
private lemma z2_kw_duality_even {D L p : ℕ} [NeZero L] (hp2 : p + 2 ≤ D)
    (heven : Even (Fintype.card (HypercubicCell D L (p + 1)))) {β : ℝ} (hβ : 0 < β) :
    (finitePartitionFun D L p (ZMod 2) β z2Action : ℂ) = ((Real.sinh (2 * β) / 2) ^
      (Fintype.card (HypercubicCell D L (p + 1)) / 2) : ℂ) * gaugedDualPartitionFun D L
      (D - p - 2) (ZMod 2) (fun _ a ↦ (Real.exp (-z2DualCoupling β * z2Action a) : ℂ)) := by
  rw [z2_kw_duality hp2 hβ]; rcases heven with ⟨k, hk⟩
  rw [show Fintype.card (HypercubicCell D L (p + 1)) / 2 = k by omega, hk, ← two_mul, pow_mul,
    ← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg (Real.sinh_pos_iff.mpr
      (by positivity)).le zero_le_two)]; push_cast; rfl
private lemma card_hypercubicCell_eq (D L p : ℕ) [NeZero L] :
    Fintype.card (HypercubicCell D L p) = L ^ D * Nat.choose D p := by
  let pe : { I : Finset (Fin D) // I.card = p } ≃ (univ : Finset (Fin D)).powersetCard p :=
    ⟨fun ⟨I, hI⟩ ↦ ⟨I, mem_powersetCard.mpr ⟨subset_univ I, hI⟩⟩,
     fun ⟨I, hI⟩ ↦ ⟨I, (mem_powersetCard.mp hI).2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr (hypercubicCellEquiv D L p), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, Fintype.card_congr pe, Fintype.card_coe,
    card_powersetCard, card_univ, Fintype.card_fin]
/-- 2D $\mathbb{Z}_2$ Ising self-duality ($D = 2, p = 0$). -/
theorem z2_ising_2d_duality (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 < β) :
    (finitePartitionFun 2 L 0 (ZMod 2) β z2Action : ℂ) = ((Real.sinh (2 * β) / 2) ^
      (Fintype.card (HypercubicCell 2 L 1) / 2) : ℂ) * gaugedDualPartitionFun 2 L 0 (ZMod 2)
      (fun _ a ↦ (Real.exp (-z2DualCoupling β * z2Action a) : ℂ)) := z2_kw_duality_even
  (by decide) (by rw [card_hypercubicCell_eq, show Nat.choose 2 1 = 2 by decide]
                  exact ⟨L ^ 2, by ring⟩) hβ
/-- 4D $\mathbb{Z}_2$ pure lattice gauge self-duality ($D = 4, p = 1$). -/
theorem z2_gauge_4d_duality (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 < β) :
    (finitePartitionFun 4 L 1 (ZMod 2) β z2Action : ℂ) = ((Real.sinh (2 * β) / 2) ^
      (Fintype.card (HypercubicCell 4 L 2) / 2) : ℂ) * gaugedDualPartitionFun 4 L 1 (ZMod 2)
      (fun _ a ↦ (Real.exp (-z2DualCoupling β * z2Action a) : ℂ)) := z2_kw_duality_even
  (by decide) (by rw [card_hypercubicCell_eq, show Nat.choose 4 2 = 6 by decide]
                  exact ⟨3 * L ^ 4, by ring⟩) hβ

/-! ### 5. 3D Compact U(1) Villain Poisson Resummation & Monopole Gas -/
/-- Villain quadratic Poisson resummation formula. -/
theorem poissonResummation_quadratic {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (∑' n : ℤ, Complex.exp (-(a : ℂ) * ((y : ℂ) - n) ^ 2)) =
      (Real.sqrt (Real.pi / a) : ℂ) * ∑' k : ℤ, Complex.exp (-((Real.pi ^ 2 / a : ℝ) : ℂ) *
        (k : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) := by
  have h := Complex.tsum_exp_neg_quadratic (a := ((Real.pi / a : ℝ) : ℂ))
    (by simpa using div_pos Real.pi_pos ha) (Complex.I * (y : ℂ))
  have hlhs : (∑' k : ℤ, Complex.exp (-Real.pi * ((Real.pi / a : ℝ) : ℂ) * (k : ℂ) ^ 2 +
      2 * Real.pi * (Complex.I * (y : ℂ)) * (k : ℂ))) = ∑' k : ℤ, Complex.exp
      (-((Real.pi ^ 2 / a : ℝ) : ℂ) * (k : ℂ) ^ 2 - 2 * Real.pi * Complex.I * k * y) := by
    rw [← (Equiv.neg ℤ).tsum_eq]; exact tsum_congr fun k ↦ by
      simp only [Equiv.neg_apply, Int.cast_neg]; push_cast; congr 1; ring
  have hrhs : (∑' n : ℤ, Complex.exp (-Real.pi / ((Real.pi / a : ℝ) : ℂ) *
      ((n : ℂ) + Complex.I * (Complex.I * y)) ^ 2)) = ∑' n : ℤ, Complex.exp
      (-(a : ℂ) * ((y : ℂ) - n) ^ 2) := tsum_congr fun n ↦ by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]; congr 1; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr ha.ne']
    ring
  rw [hlhs, hrhs, show ((Real.pi / a : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / a) : ℂ) by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_pos Real.pi_pos ha).le]; push_cast; rfl,
    one_div] at h
  exact (inv_mul_eq_iff_eq_mul₀ (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)).ne')).mp h.symm
/-- Villain Poisson resummation at coupling $a = \beta / 2$. -/
theorem villain_poisson_step {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    (∑' n : ℤ, Complex.exp (-((β / 2 : ℝ) : ℂ) * ((y : ℂ) - n) ^ 2)) =
      (Real.sqrt (2 * Real.pi / β) : ℂ) * ∑' k : ℤ, Complex.exp
        (-((2 * Real.pi ^ 2 / β : ℝ) : ℂ) * (k : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) := by
  simpa only [show Real.pi / (β / 2) = 2 * Real.pi / β by ring, show Real.pi ^ 2 / (β / 2) =
    2 * Real.pi ^ 2 / β by ring] using poissonResummation_quadratic (div_pos hβ zero_lt_two) y
/-- Positive-semidefinite discrete lattice Laplacian $(-\Delta_{\mathrm{lat}}) = B^T B$ on
0-cochains of $\Lambda_D(L)$. -/
noncomputable def latticeLaplacian (D L : ℕ) [NeZero L] :
    Matrix (HypercubicCell D L 0) (HypercubicCell D L 0) ℝ :=
  (Matrix.of fun (c₁ : HypercubicCell D L 1) (c₀ : HypercubicCell D L 0) ↦ (inc c₁ c₀ : ℝ))ᴴ *
    Matrix.of fun c₁ c₀ ↦ (inc c₁ c₀ : ℝ)
lemma latticeLaplacian_def (D L : ℕ) [NeZero L] : latticeLaplacian D L = (Matrix.of fun
    (c₁ : HypercubicCell D L 1) (c₀ : HypercubicCell D L 0) ↦ (inc c₁ c₀ : ℝ))ᴴ *
      Matrix.of fun c₁ c₀ ↦ (inc c₁ c₀ : ℝ) := by rfl
lemma latticeLaplacian_posSemidef (D L : ℕ) [NeZero L] : (latticeLaplacian D L).PosSemidef := by
  rw [latticeLaplacian_def]; exact Matrix.posSemidef_conjTranspose_mul_self _
theorem latticeLaplacian_dotProduct_mulVec (D L : ℕ) [NeZero L] (φ : HypercubicCell D L 0 → ℝ) :
    φ ⬝ᵥ (latticeLaplacian D L).mulVec φ = ∑ c₁ : HypercubicCell D L 1, (cobdry φ c₁) ^ 2 := by
  rw [latticeLaplacian_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [Matrix.mulVec, dotProduct, cobdry_apply, sq]
/-- Mass-regulated discrete lattice Laplacian $m^2 I + (-\Delta_{\mathrm{lat}})$ is `PosDef`. -/
theorem latticeLaplacian_add_mass_posDef (D L : ℕ) [NeZero L] {m : ℝ} (hm : m ≠ 0) :
    (m ^ 2 • (1 : Matrix (HypercubicCell D L 0) (HypercubicCell D L 0) ℝ) +
      latticeLaplacian D L).PosDef :=
  (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hm)).add_posSemidef (latticeLaplacian_posSemidef D L)
/-- Multivariate Gaussian Fourier integral for a positive-definite real matrix $A$. -/
theorem gaussian_fourier_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (t : EuclideanSpace ℝ ι) :
    ∫ x : EuclideanSpace ℝ ι,
        Complex.exp (-(⟪x, A.toEuclideanLin x⟫ / 2 : ℂ) + (⟪x, t⟫ : ℂ) * Complex.I) =
      (((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-((t ⬝ᵥ A⁻¹ *ᵥ t : ℝ) : ℂ) / 2) := by
  let S := A⁻¹; have hS := hA.inv; have hdet := hA.det_pos; have hdetS := hS.det_pos
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hchar := charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS.posSemidef t
  rw [charFun_apply, multivariateGaussian_eq_withDensity hS 0,
    integral_withDensity_eq_integral_toReal_smul (measurable_multivariateGaussianPDF 0 S)
      (Filter.Eventually.of_forall fun x ↦ multivariateGaussianPDF_lt_top 0 S x)] at hchar
  have hexp (x : EuclideanSpace ℝ ι) : (multivariateGaussianPDF 0 S x).toReal •
      Complex.exp ((⟪x, t⟫ : ℂ) * Complex.I) = (c : ℂ) *
        Complex.exp (-(⟪x, A.toEuclideanLin x⟫ / 2 : ℂ) + (⟪x, t⟫ : ℂ) * Complex.I) := by
    rw [toReal_multivariateGaussianPDF, Complex.real_smul, multivariateGaussianPDFReal_def]
    dsimp only [S, c]; rw [sub_zero, Matrix.nonsing_inv_nonsing_inv _ hdet.ne'.isUnit,
      Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, mul_assoc,
      ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hexp, integral_const_mul] at hchar
  rw [(eq_inv_mul_iff_mul_eq₀ (Complex.ofReal_ne_zero.mpr (by positivity))).mpr hchar,
    ← Complex.ofReal_inv, show c⁻¹ = (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * A.det ^
      (-(1 : ℝ) / 2) by
      dsimp only [c]; rw [show S.det = A.det⁻¹ by simp [S, Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv'], mul_inv, ← Real.rpow_neg (by positivity), Real.inv_rpow hdet.le,
        inv_inv]; congr 2; ring]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]
/-- 3D compact $\mathrm{U}(1)$ monopole-gas Gaussian integration for `A.PosDef`. -/
theorem latticeMonopoleGas_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {β : ℝ} (hβ : 0 < β) (n : ι → ℤ) :
    ((Real.sqrt (2 * Real.pi / β)) ^ Fintype.card ι : ℂ) *
        ∫ φ : EuclideanSpace ℝ ι,
          Complex.exp (-((2 * Real.pi ^ 2 / β : ℝ) : ℂ) * (⟪φ, A.toEuclideanLin φ⟫ : ℂ) +
            2 * Real.pi * Complex.I * ∑ i : ι, (n i : ℂ) * (φ i : ℂ)) =
      ((A.det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-((β / 2 : ℝ) : ℂ) *
          (((fun i ↦ (n i : ℝ)) ⬝ᵥ A⁻¹ *ᵥ (fun i ↦ (n i : ℝ)) : ℝ) : ℂ)) := by
  let c : ℝ := 4 * Real.pi ^ 2 / β; have hc : 0 < c := by positivity
  let t : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (n i : ℝ))
  have hlin φ : -(⟪φ, (c • A).toEuclideanLin φ⟫ / 2 : ℂ) + (⟪φ, t⟫ : ℂ) * Complex.I =
      -((2 * Real.pi ^ 2 / β : ℝ) : ℂ) * (⟪φ, A.toEuclideanLin φ⟫ : ℂ) +
        2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (φ i : ℂ) := by
    rw [show ⟪φ, (c • A).toEuclideanLin φ⟫ = c * ⟪φ, A.toEuclideanLin φ⟫ by
        simp [Matrix.toLpLin_apply, map_smul, inner_smul_right],
      show ⟪φ, t⟫ = 2 * Real.pi * ∑ i, (n i : ℝ) * φ i by
        simp only [t, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_sum]
        exact sum_congr rfl fun i _ ↦ by ring]; push_cast [c]; ring
  have hgauss := gaussian_fourier_integral (hA.smul hc) t; simp_rw [hlin] at hgauss; rw [hgauss]
  have hquad : (t ⬝ᵥ (c • A)⁻¹ *ᵥ t : ℝ) / 2 =
      (β / 2) * ((fun i ↦ (n i : ℝ)) ⬝ᵥ A⁻¹ *ᵥ (fun i ↦ (n i : ℝ))) := by
    let _ := invertibleOfNonzero hc.ne'
    rw [show (c • A)⁻¹ = c⁻¹ • A⁻¹ by
        simpa [invOf_eq_inv] using Matrix.inv_smul A c hA.det_pos.ne'.isUnit,
      show (⇑t : ι → ℝ) = (2 * Real.pi) • (fun i ↦ (n i : ℝ)) from rfl,
      Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, ← show c⁻¹ * (2 * Real.pi * (2 * Real.pi)) / 2 =
        β / 2 by dsimp only [c]; field_simp [Real.pi_ne_zero, hβ.ne']; norm_num]; ring
  have hpref : (Real.sqrt (2 * Real.pi / β)) ^ Fintype.card ι * ((2 * Real.pi) ^
      ((Fintype.card ι : ℝ) / 2) * (c • A).det ^ (-(1 : ℝ) / 2)) = A.det ^ (-(1 : ℝ) / 2) := by
    let N : ℝ := Fintype.card ι; rw [Matrix.det_smul A c, Real.mul_rpow (pow_nonneg hc.le _)
      hA.det_pos.le, ← Real.rpow_natCast c, ← Real.rpow_mul hc.le, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * N = N / 2 by ring,
      show N * (-(1 : ℝ) / 2) = -(N / 2) by ring, Real.rpow_neg hc.le, ← Real.inv_rpow hc.le,
      ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), ← mul_assoc _ (c⁻¹ ^ _),
      ← Real.mul_rpow (by positivity) (by positivity), show 2 * Real.pi / β * (2 * Real.pi) *
        c⁻¹ = 1 by dsimp only [c]; field_simp; norm_num, Real.one_rpow, one_mul]
  rw [← Complex.ofReal_pow, ← mul_assoc, ← Complex.ofReal_mul, hpref]; congr 2
  rw [← Complex.ofReal_neg, show -(t.ofLp ⬝ᵥ (c • A)⁻¹ *ᵥ t.ofLp) = -(β * ((fun i ↦
    (n i : ℝ)) ⬝ᵥ A⁻¹ *ᵥ (fun i ↦ (n i : ℝ)))) by linarith [hquad]]; push_cast; ring
/-- 3D massive lattice Laplacian specialization of `latticeMonopoleGas_gaussian`. -/
theorem latticeMonopoleGas_3d_massive (L : ℕ) [NeZero L] {m β : ℝ} (hm : m ≠ 0) (hβ : 0 < β)
    (n : HypercubicCell 3 L 0 → ℤ) : ((Real.sqrt (2 * Real.pi / β)) ^ Fintype.card
      (HypercubicCell 3 L 0) : ℂ) * ∫ φ : EuclideanSpace ℝ (HypercubicCell 3 L 0), Complex.exp
        (-((2 * Real.pi ^ 2 / β : ℝ) : ℂ) * (⟪φ, (m ^ 2 • (1 : Matrix (HypercubicCell 3 L 0)
          (HypercubicCell 3 L 0) ℝ) + latticeLaplacian 3 L).toEuclideanLin φ⟫ : ℂ) +
          2 * Real.pi * Complex.I * ∑ i : HypercubicCell 3 L 0, (n i : ℂ) * (φ i : ℂ)) =
      (((m ^ 2 • (1 : Matrix (HypercubicCell 3 L 0) (HypercubicCell 3 L 0) ℝ) +
          latticeLaplacian 3 L).det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-((β / 2 : ℝ) : ℂ) *
          (((fun i ↦ (n i : ℝ)) ⬝ᵥ (m ^ 2 • (1 : Matrix (HypercubicCell 3 L 0)
            (HypercubicCell 3 L 0) ℝ) + latticeLaplacian 3 L)⁻¹ *ᵥ (fun i ↦ (n i : ℝ)) : ℝ) :
            ℂ)) := latticeMonopoleGas_gaussian (latticeLaplacian_add_mass_posDef 3 L hm) hβ n
end Papers.arxiv_2507_06555

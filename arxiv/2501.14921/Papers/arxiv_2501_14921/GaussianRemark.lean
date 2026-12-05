module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliana G. F. Souza, Sueli I. R. Costa,
   "Achieving uniform side information gain with multilevel lattice codes over the ring of
   integers", arXiv:2501.14921 (v1), https://arxiv.org/abs/2501.14921. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.arxiv_2501_14921.UniformGain

import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Two-Square Gaussian-Integer CRT Construction and Lattice Index Coding Similarity

This module formalizes under standard Lean axioms Remark 3 and Figure 3
(`crt.pdf`, `lic.pdf`) of Juliana G. F. Souza and Sueli I. R. Costa, *"Achieving uniform side
information gain with multilevel lattice codes over the ring of integers"* (`arXiv:2501.14921v1`):
1. **Two-square Gaussian-integer product and Construction A orthogonal basis**:
   `gaussianIntToEuclidean`, `gaussianProdRe`, `gaussianProdIm`, `gaussianProd_eq_mul_gaussianInt`,
   the Brahmagupta–Fibonacci identity `sq_add_sq_gaussianProd`, CRT code identification
   `crtCode_gaussianProd`, generator equivalence `span_three_generators_eq_span_two_basis`, and
   `constructionALattice_gaussian_eq_span_basis`.
2. **Gaussian ideal lattices and lattice index coding isomorphism**:
   `isCoprime_gaussianProd`, `gaussianIdealLattice` ($\Lambda_{a,b} = \langle (a, b), (-b, a)
   \rangle_{\mathbb{Z}}$), its identification with principal ideals of $\mathbb{Z}[i]$
   (`gaussianIdealLattice_eq_map_idealSpan`), its explicit $\mathbb{Z}$-basis
   (`linearIndependent_gaussianIdealLattice_basis`, `gaussianIdealLatticeBasis`), its
   `DiscreteTopology` and `IsZLattice` instances, ideal-lattice containment and Chinese Remainder
   decomposition $\Lambda_1 \cap \Lambda_2 = \Lambda'$ and $\Lambda_1 + \Lambda_2 = \mathbb{Z}^2$,
   the additive quotient isomorphism `gaussianIndexQuotientEquiv`
   ($\varphi(\Lambda_1/\Lambda' \times \Lambda_2/\Lambda') = \mathbb{Z}^2/\Lambda'$), and quotient
   cardinalities $p_2$, $p_1$, and $p_1 p_2$.
3. **Rotated-scaled similarity to the CRT lattice index code**:
   the orthogonal reflection-rotation `gaussianConjRotIsometry` $U$ and scaling-rotation
   $S(v) = \sqrt{q} U(v)$, `gaussianSimilarity_maps_tower` showing $S(\mathbb{Z}^2) = \Lambda'$,
   $S(\Lambda') = q\mathbb{Z}^2$, $S(\Lambda_1) = \Lambda_{\{1\}}$, and
   $S(\Lambda_2) = \Lambda_{\{0\}}$, `ZLattice.AreSimilar`, the induced quotient isomorphism
   `gaussianQuotientSimilarityEquiv` ($\mathbb{Z}^2/\Lambda' \simeq_+ \Lambda'/q\mathbb{Z}^2$),
   the concrete $q = 10 = 2 \cdot 5$ instantiation `example3_gaussian_crt` and
   `example3_gaussian_index_code`, and the non-degenerate joint-hypothesis witness
   `nonvacuity_crtOverallSideInfoGain_centerDensity`.

## Main declarations
- Gaussian integers, product & CRT basis: `gaussianIntToEuclidean`, `gaussianIntToEuclidean_apply`,
  `gaussianIntToEuclidean_mk`, `gaussianProdRe`, `gaussianProdIm`,
  `gaussianProd_eq_mul_gaussianInt`, `sq_add_sq_gaussianProd`, `gaussianProd_cross_left`,
  `gaussianProd_cross_right`, `crtCode_gaussianProd`, `span_three_generators_eq_span_two_basis`,
  `constructionALattice_gaussian_eq_span_basis`, `example3_gaussian_crt`.
- Gaussian ideal lattices, $\mathbb{Z}$-basis & quotient isomorphism:
  `isCoprime_of_sq_add_sq_prime`, `isCoprime_gaussianProd`, `gaussianIdealLattice`,
  `gaussianIdealLattice_eq_map_idealSpan`, `linearIndependent_gaussianIdealLattice_basis`,
  `gaussianIdealLatticeBasis`, `gaussianIdealLattice_neg_one_three_eq`,
  `gaussianIdealLattice_le_stdEuclideanLattice`, `instDiscreteTopologyGaussianIdealLattice`,
  `isZLattice_gaussianIdealLattice`, `instIsZLatticeGaussianIdealLattice`,
  `gaussianIdealLattice_eq_constructionALattice`, `gaussianIdealLattice_prod_le_left`,
  `gaussianIdealLattice_prod_le_right`, `gaussianIdealLattice_inf_eq_prod`,
  `gaussianIdealLattice_sup_eq_stdEuclideanLattice`, `gaussianIndexQuotientEquiv`,
  `gaussianIndexQuotientEquiv_mk`, `card_quotient_gaussianIdealLattice_left`,
  `card_quotient_gaussianIdealLattice_right`,
  `card_quotient_stdEuclideanLattice_gaussianIdealLattice`.
- Rotated-scaled similarity, $q = 10$ Figure 3 instantiation & non-vacuity:
  `gaussianConjRotIsometry`, `gaussianSimilarity_maps_tower`,
  `areSimilar_gaussianIdealLattice_stdEuclideanLattice`, `gaussianQuotientSimilarityEquiv`,
  `gaussianQuotientSimilarityEquiv_mk`, `example3_gaussian_index_code`,
  `nonvacuity_crtOverallSideInfoGain_centerDensity`.

## Source correspondence
- Remark 3 (`\label{finalremark}`, `main.tex:530–541`) and
  Figure 3 (`crt.pdf`, `lic.pdf`).

## Source discrepancy notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2501_14921
open EuclideanGeometry Function MeasureTheory Metric Module Set Submodule
open scoped BigOperators Pointwise RealInnerProductSpace Topology

private theorem euclideanSpace_fin2_ext {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private theorem fin2_int_ext {x y : Fin 2 → ℤ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private def linearEquivQuotientEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E ≃ₗ[ℝ] E) {A₁ A₂ B₁ B₂ : Submodule ℤ E}
    (h₂ : L '' (A₂ : Set E) = (B₂ : Set E)) (h₁ : L '' (A₁ : Set E) = (B₁ : Set E)) :
    (A₂ ⧸ A₁.submoduleOf A₂) ≃+ (B₂ ⧸ B₁.submoduleOf B₂) :=
  let LZ : E →ₗ[ℤ] E := L.toLinearMap.restrictScalars ℤ
  have hA₂ : ∀ x : A₂, LZ x.1 ∈ B₂ := fun x ↦ by
    change L x.1 ∈ (B₂ : Set E); rw [← h₂]; exact ⟨x.1, x.2, rfl⟩
  have hA₁ : ∀ x : A₂, x.1 ∈ A₁ ↔ LZ x.1 ∈ B₁ := fun x ↦ by
    constructor
    · intro hx; change L x.1 ∈ (B₁ : Set E); rw [← h₁]; exact ⟨x.1, hx, rfl⟩
    · intro hLx; change L x.1 ∈ (B₁ : Set E) at hLx; rw [← h₁] at hLx
      obtain ⟨y, hy, hyEq⟩ := hLx; rwa [← L.injective hyEq]
  let g : A₂ →ₗ[ℤ] B₂ := (LZ.comp A₂.subtype).codRestrict B₂ hA₂
  let f : A₂ →ₗ[ℤ] (B₂ ⧸ B₁.submoduleOf B₂) := (Submodule.mkQ _).comp g
  have hker : A₁.submoduleOf A₂ ≤ LinearMap.ker f := fun x hx ↦
    (Submodule.Quotient.mk_eq_zero _).mpr ((hA₁ x).mp hx)
  AddEquiv.ofBijective (Submodule.liftQ _ f hker).toAddMonoidHom
    ⟨by
      intro q₁ q₂ hqEq
      refine Quotient.inductionOn₂' q₁ q₂ (fun x y hxy ↦ ?_) hqEq
      change Submodule.Quotient.mk (g x) = Submodule.Quotient.mk (g y) at hxy
      change Submodule.Quotient.mk x = Submodule.Quotient.mk y
      rw [Submodule.Quotient.eq] at hxy ⊢
      have hsub : LZ (x - y).1 ∈ B₁ := by
        change g x - g y ∈ B₁.submoduleOf B₂ at hxy
        have heq : LZ (x - y).1 = (g x - g y).1 := by
          change LZ (x.1 - y.1) = LZ x.1 - LZ y.1; exact LZ.map_sub x.1 y.1
        rw [heq]; exact hxy
      exact (hA₁ (x - y)).mpr hsub,
    by
      intro r; refine Quotient.inductionOn' r fun y ↦ ?_
      have hy : y.1 ∈ L '' (A₂ : Set E) := by rw [h₂]; exact y.2
      obtain ⟨x, hx, hxEq⟩ := hy
      refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
      change Submodule.Quotient.mk (g ⟨x, hx⟩) = Submodule.Quotient.mk y
      congr 1; exact Subtype.ext hxEq⟩

/-! ### Section 1: Two-Square Gaussian-Integer Product and Construction A Orthogonal Basis -/
section TwoSquareGaussianConstruction
/-- Real part $a = a_1 a_2 - b_1 b_2$ of $(a_1 + b_1 i)(a_2 + b_2 i)$. -/
def gaussianProdRe (a₁ b₁ a₂ b₂ : ℤ) : ℤ := a₁ * a₂ - b₁ * b₂
/-- Definitional unfolding of `gaussianProdRe`. -/
theorem gaussianProdRe_def (a₁ b₁ a₂ b₂ : ℤ) :
    gaussianProdRe a₁ b₁ a₂ b₂ = a₁ * a₂ - b₁ * b₂ := by rfl
/-- Imaginary part $b = a_2 b_1 + a_1 b_2$ of $(a_1 + b_1 i)(a_2 + b_2 i)$. -/
def gaussianProdIm (a₁ b₁ a₂ b₂ : ℤ) : ℤ := a₂ * b₁ + a₁ * b₂
/-- Definitional unfolding of `gaussianProdIm`. -/
theorem gaussianProdIm_def (a₁ b₁ a₂ b₂ : ℤ) :
    gaussianProdIm a₁ b₁ a₂ b₂ = a₂ * b₁ + a₁ * b₂ := by rfl
/-- Canonical $\mathbb{Z}$-linear embedding $\mathbb{Z}[i] \to \mathbb{R}^2$,
sending $a + b i \mapsto (a, b)$. -/
def gaussianIntToEuclidean : GaussianInt →ₗ[ℤ] EuclideanSpace ℝ (Fin 2) where
  toFun z := intToEuclidean ![z.re, z.im]
  map_add' z w := by rw [← map_add]; exact congrArg intToEuclidean (fin2_int_ext rfl rfl)
  map_smul' k z := by
    simp only [RingHom.id_apply, ← map_smul]
    exact congrArg intToEuclidean (fin2_int_ext (by simp) (by simp))
/-- Evaluation of `gaussianIntToEuclidean` at a Gaussian integer $z \in \mathbb{Z}[i]$. -/
@[simp]
theorem gaussianIntToEuclidean_apply (z : GaussianInt) :
    gaussianIntToEuclidean z = intToEuclidean ![z.re, z.im] := by rfl
/-- Evaluation of `gaussianIntToEuclidean` at `⟨a, b⟩ : GaussianInt`. -/
theorem gaussianIntToEuclidean_mk (a b : ℤ) :
    gaussianIntToEuclidean (⟨a, b⟩ : GaussianInt) = intToEuclidean ![a, b] := by rfl
/-- `gaussianProdRe` and `gaussianProdIm` equal the real and imaginary parts of multiplication in
`GaussianInt`. -/
theorem gaussianProd_eq_mul_gaussianInt (a₁ b₁ a₂ b₂ : ℤ) :
    gaussianProdRe a₁ b₁ a₂ b₂ = ((⟨a₁, b₁⟩ : GaussianInt) * ⟨a₂, b₂⟩).re ∧
      gaussianProdIm a₁ b₁ a₂ b₂ = ((⟨a₁, b₁⟩ : GaussianInt) * ⟨a₂, b₂⟩).im := by
  constructor <;> simp [gaussianProdRe_def, gaussianProdIm_def] <;> ring
private theorem gaussianProdRe_comm (a₁ b₁ a₂ b₂ : ℤ) :
    gaussianProdRe a₁ b₁ a₂ b₂ = gaussianProdRe a₂ b₂ a₁ b₁ := by
  rw [gaussianProdRe_def, gaussianProdRe_def]; ring
private theorem gaussianProdIm_comm (a₁ b₁ a₂ b₂ : ℤ) :
    gaussianProdIm a₁ b₁ a₂ b₂ = gaussianProdIm a₂ b₂ a₁ b₁ := by
  rw [gaussianProdIm_def, gaussianProdIm_def]; ring
/-- Brahmagupta–Fibonacci two-square identity:
$(a_1 a_2 - b_1 b_2)^2 + (a_2 b_1 + a_1 b_2)^2 = (a_1^2 + b_1^2)(a_2^2 + b_2^2)$. -/
theorem sq_add_sq_gaussianProd (a₁ b₁ a₂ b₂ : ℤ) :
    (gaussianProdRe a₁ b₁ a₂ b₂) ^ 2 + (gaussianProdIm a₁ b₁ a₂ b₂) ^ 2 =
      (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by
  rw [gaussianProdRe_def, gaussianProdIm_def]; ring
/-- Left determinant identity $a_1 b - b_1 a = (a_1^2 + b_1^2) b_2$. -/
theorem gaussianProd_cross_left (a₁ b₁ a₂ b₂ : ℤ) :
    a₁ * gaussianProdIm a₁ b₁ a₂ b₂ - b₁ * gaussianProdRe a₁ b₁ a₂ b₂ =
      (a₁ ^ 2 + b₁ ^ 2) * b₂ := by
  rw [gaussianProdRe_def, gaussianProdIm_def]; ring
/-- Right determinant identity $a_2 b - b_2 a = (a_2^2 + b_2^2) b_1$. -/
theorem gaussianProd_cross_right (a₁ b₁ a₂ b₂ : ℤ) :
    a₂ * gaussianProdIm a₁ b₁ a₂ b₂ - b₂ * gaussianProdRe a₁ b₁ a₂ b₂ =
      (a₂ ^ 2 + b₂ ^ 2) * b₁ := by
  rw [gaussianProdRe_def, gaussianProdIm_def]; ring
private theorem cyclicGeneratorCode_two_eq_of_cross_dvd {p : ℕ} (hp : Nat.Prime p)
    {u v x y : ℤ} (huv : u ^ 2 + v ^ 2 = (p : ℤ))
    (hxy_ne : (fun i : Fin 2 ↦ (![x, y] i : ZMod p)) ≠ 0)
    (hcross : (p : ℤ) ∣ (u * y - v * x)) :
    cyclicGeneratorCode p ![x, y] = cyclicGeneratorCode p ![u, v] := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hzero : (u : ZMod p) * (y : ZMod p) - (v : ZMod p) * (x : ZMod p) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (u * y - v * x) p).mpr hcross
    push_cast at this; exact this
  have huv_eq : (u : ZMod p) * (y : ZMod p) = (v : ZMod p) * (x : ZMod p) := sub_eq_zero.mp hzero
  have huv_sum : ∑ i : Fin 2, (![u, v] i : ℤ) ^ 2 = (p : ℤ) := by rw [Fin.sum_univ_two]; exact huv
  have huv_ne := generator_ne_zero_of_sum_sq_eq hp.one_lt huv_sum
  by_cases hu0 : (u : ZMod p) = 0
  · have hv0 : (v : ZMod p) ≠ 0 := by
      intro hv0; apply huv_ne; ext i; fin_cases i <;> simp [hu0, hv0]
    have hx0 : (x : ZMod p) = 0 := by
      have hvx : (v : ZMod p) * (x : ZMod p) = 0 := by rw [← huv_eq, hu0, zero_mul]
      exact (mul_eq_zero.mp hvx).resolve_left hv0
    have hsmul : ∀ i : Fin 2,
        (![x, y] i : ZMod p) = ((y : ZMod p) * (v : ZMod p)⁻¹) * (![u, v] i : ZMod p) := by
      intro i; fin_cases i <;> [simp [hx0, hu0]; { dsimp; rw [inv_mul_cancel_right₀ hv0] }]
    have hμ0 : (y : ZMod p) * (v : ZMod p)⁻¹ ≠ 0 := by
      intro h0; apply hxy_ne; ext i; rw [hsmul i, h0, zero_mul]; rfl
    exact (cyclicGeneratorCode_eq_of_isUnit_smul (IsUnit.mk0 _ hμ0) hsmul).symm
  · have hsmul : ∀ i : Fin 2,
        (![x, y] i : ZMod p) = ((x : ZMod p) * (u : ZMod p)⁻¹) * (![u, v] i : ZMod p) := by
      intro i; fin_cases i
      · dsimp; rw [inv_mul_cancel_right₀ hu0]
      · dsimp; apply mul_right_cancel₀ hu0
        calc (y : ZMod p) * (u : ZMod p) = (u : ZMod p) * (y : ZMod p) := mul_comm _ _
          _ = (v : ZMod p) * (x : ZMod p) := huv_eq
          _ = (x : ZMod p) * ((u : ZMod p)⁻¹ * (u : ZMod p)) * (v : ZMod p) := by
            rw [inv_mul_cancel₀ hu0, mul_one, mul_comm]
          _ = (x : ZMod p) * (u : ZMod p)⁻¹ * (v : ZMod p) * (u : ZMod p) := by ring
    have hμ0 : (x : ZMod p) * (u : ZMod p)⁻¹ ≠ 0 := by
      intro h0; apply hxy_ne; ext i; rw [hsmul i, h0, zero_mul]; rfl
    exact (cyclicGeneratorCode_eq_of_isUnit_smul (IsUnit.mk0 _ hμ0) hsmul).symm
/-- For distinct primes $p_1 = a_1^2 + b_1^2$ and $p_2 = a_2^2 + b_2^2$, the Gaussian product
$(a, b) = (a_1 a_2 - b_1 b_2, a_2 b_1 + a_1 b_2)$ satisfies
$\langle (a, b) \bmod p_1 \rangle = \langle (a_1, b_1) \bmod p_1 \rangle$,
$\langle (a, b) \bmod p_2 \rangle = \langle (a_2, b_2) \bmod p_2 \rangle$, and
$\mathrm{crtCode}\ ![p_1, p_2]\ \mathcal{C} =
\langle (a, b) \bmod \mathrm{prodMod}\ ![p_1, p_2] \rangle$. -/
theorem crtCode_gaussianProd {p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hne : p₁ ≠ p₂) {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = (p₁ : ℤ)) (h₂ : a₂ ^ 2 + b₂ ^ 2 = (p₂ : ℤ)) :
    let a := gaussianProdRe a₁ b₁ a₂ b₂; let b := gaussianProdIm a₁ b₁ a₂ b₂
    cyclicGeneratorCode p₁ ![a, b] = cyclicGeneratorCode p₁ ![a₁, b₁] ∧
      cyclicGeneratorCode p₂ ![a, b] = cyclicGeneratorCode p₂ ![a₂, b₂] ∧
      crtCode ![p₁, p₂]
        (fun j : Fin 2 ↦ cyclicGeneratorCode (![p₁, p₂] j) (![![a₁, b₁], ![a₂, b₂]] j)) =
        cyclicGeneratorCode (prodMod ![p₁, p₂]) ![a, b] := by
  dsimp only; set a := gaussianProdRe a₁ b₁ a₂ b₂; set b := gaussianProdIm a₁ b₁ a₂ b₂
  have hp_prime : ∀ j : Fin 2, Nat.Prime (![p₁, p₂] j) := fun j ↦ by
    fin_cases j <;> simp [hp₁, hp₂]
  have hp_inj : Function.Injective (![p₁, p₂] : Fin 2 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hprod : prodMod ![p₁, p₂] = p₁ * p₂ := by rw [prodMod_def, Fin.prod_univ_two]; rfl
  have hab_sum : ∑ i : Fin 2, (![a, b] i : ℤ) ^ 2 = (prodMod ![p₁, p₂] : ℤ) := by
    rw [Fin.sum_univ_two, hprod, Nat.cast_mul, ← h₁, ← h₂]; exact sq_add_sq_gaussianProd a₁ b₁ a₂ b₂
  have hc₁ : cyclicGeneratorCode p₁ ![a, b] = cyclicGeneratorCode p₁ ![a₁, b₁] := by
    refine cyclicGeneratorCode_two_eq_of_cross_dvd hp₁ h₁
      (generator_mod_prime_ne_zero hp_prime hp_inj hab_sum 0) ?_
    rw [gaussianProd_cross_left, h₁]; exact dvd_mul_right _ _
  have hc₂ : cyclicGeneratorCode p₂ ![a, b] = cyclicGeneratorCode p₂ ![a₂, b₂] := by
    refine cyclicGeneratorCode_two_eq_of_cross_dvd hp₂ h₂
      (generator_mod_prime_ne_zero hp_prime hp_inj hab_sum 1) ?_
    rw [gaussianProd_cross_right, h₂]; exact dvd_mul_right _ _
  refine ⟨hc₁, hc₂, ?_⟩
  ext c; choose z hz using fun i : Fin 2 ↦ ZMod.intCast_surjective (c i)
  have hcz : c = fun i ↦ (z i : ZMod (prodMod ![p₁, p₂])) := funext fun i ↦ (hz i).symm
  rw [hcz, mem_crtCode_iff]
  have hiff := forall_mem_cyclicGeneratorCode_iff
    (pairwise_coprime_of_prime_injective hp_prime hp_inj) Finset.univ ![a, b] z
  rw [← prodMod_def] at hiff; constructor
  · intro h; refine hiff.mp fun j _ ↦ ?_; fin_cases j <;>
      [simpa [hc₁, crtProj_intCast] using h 0; simpa [hc₂, crtProj_intCast] using h 1]
  · intro h j; have hj := hiff.mpr h j (Finset.mem_univ j); fin_cases j <;>
      [simpa [hc₁, crtProj_intCast] using hj; simpa [hc₂, crtProj_intCast] using hj]
/-- When $a^2 + b^2 = q$ and $\gcd(a, b) = 1$, the three-vector generator set
$\{(a, b), (q, 0), (0, q)\}$ and the two-vector orthogonal basis $\{(a, b), (-b, a)\}$ span the
same $\mathbb{Z}$-submodule of $\mathbb{Z}^2$. -/
theorem span_three_generators_eq_span_two_basis {q : ℕ} {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (q : ℤ)) (hcop : IsCoprime a b) :
    Submodule.span ℤ ({![a, b], ![(q : ℤ), 0], ![0, (q : ℤ)]} : Set (Fin 2 → ℤ)) =
      Submodule.span ℤ ({![a, b], ![-b, a]} : Set (Fin 2 → ℤ)) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro v (rfl | rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · have hq0 : (![(q : ℤ), 0] : Fin 2 → ℤ) = a • ![a, b] - b • ![-b, a] := by
        refine fin2_int_ext ?_ ?_ <;> simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;> [linear_combination -hab; ring]
      rw [hq0]; exact Submodule.sub_mem _ (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))
    · have h0q : (![0, (q : ℤ)] : Fin 2 → ℤ) = b • ![a, b] + a • ![-b, a] := by
        refine fin2_int_ext ?_ ?_ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;> [ring; linear_combination -hab]
      rw [h0q]; exact Submodule.add_mem _ (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]; rintro v (rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · obtain ⟨u, v, huv⟩ := hcop
      have hba : (![-b, a] : Fin 2 → ℤ) =
          (v * a - u * b) • ![a, b] - v • ![(q : ℤ), 0] + u • ![0, (q : ℤ)] := by
        refine fin2_int_ext ?_ ?_ <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        · linear_combination -v * hab + b * huv
        · linear_combination u * hab - a * huv
      rw [hba]; exact Submodule.add_mem _ (Submodule.sub_mem _
        (Submodule.smul_mem _ (v * a - u * b) (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ v (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ u (Submodule.subset_span (by simp)))
/-- The Construction A lattice $\Lambda' = \Lambda_A(\langle (a, b) \bmod q \rangle)$ is generated
over $\mathbb{Z}$ by $\{(a, b), (q, 0), (0, q)\}$, and when $a^2 + b^2 = q$ with $\gcd(a, b) = 1$,
it has $\mathbb{Z}$-span equal to that of the orthogonal basis $\{(a, b), (-b, a)\}$. -/
theorem constructionALattice_gaussian_eq_span_basis {q : ℕ} {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (q : ℤ)) (hcop : IsCoprime a b) :
    constructionALattice (cyclicGeneratorCode q ![a, b]) =
      (Submodule.span ℤ
        ({![a, b], ![(q : ℤ), 0], ![0, (q : ℤ)]} : Set (Fin 2 → ℤ))).map intToEuclidean ∧
    constructionALattice (cyclicGeneratorCode q ![a, b]) =
      (Submodule.span ℤ ({![a, b], ![-b, a]} : Set (Fin 2 → ℤ))).map intToEuclidean := by
  have hgen : constructionALattice (cyclicGeneratorCode q ![a, b]) =
      (Submodule.span ℤ
        ({![a, b], ![(q : ℤ), 0], ![0, (q : ℤ)]} : Set (Fin 2 → ℤ))).map intToEuclidean := by
    ext w; rw [mem_constructionALattice_iff, Submodule.mem_map]
    refine exists_congr fun z ↦ and_congr_left fun _ ↦ ?_
    rw [mem_cyclicGeneratorCode_intCast_iff]; constructor
    · rintro ⟨U, hU⟩; obtain ⟨m₀, hm₀⟩ := hU 0; obtain ⟨m₁, hm₁⟩ := hU 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm₀ hm₁
      have hz : z = U • ![a, b] + m₀ • ![(q : ℤ), 0] + m₁ • ![0, (q : ℤ)] := by
        refine fin2_int_ext ?_ ?_ <;>
          [change z 0 = U * a + m₀ * (q : ℤ) + m₁ * 0;
           change z 1 = U * b + m₀ * 0 + m₁ * (q : ℤ)] <;> linarith
      rw [hz]; exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ U (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ m₀ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ m₁ (Submodule.subset_span (by simp)))
    · intro hz; refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ (rfl | rfl | rfl) <;>
          [exact ⟨1, fun i ↦ by fin_cases i <;> simp⟩;
           exact ⟨0, fun i ↦ by fin_cases i <;> simp⟩;
           exact ⟨0, fun i ↦ by fin_cases i <;> simp⟩]
      · exact ⟨0, fun _ ↦ by simp⟩
      · rintro x y _ _ ⟨Ux, hUx⟩ ⟨Uy, hUy⟩; refine ⟨Ux + Uy, fun i ↦ ?_⟩
        have hsplit : (x + y) i - (Ux + Uy) * ![a, b] i =
            (x i - Ux * ![a, b] i) + (y i - Uy * ![a, b] i) := by simp only [Pi.add_apply]; ring
        rw [hsplit]; exact dvd_add (hUx i) (hUy i)
      · rintro k x _ ⟨Ux, hUx⟩; refine ⟨k * Ux, fun i ↦ ?_⟩
        have hsplit : (k • x) i - k * Ux * ![a, b] i = k * (x i - Ux * ![a, b] i) := by
          simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hsplit]; exact dvd_mul_of_dvd_right (hUx i) k
  exact ⟨hgen, by rw [hgen, span_three_generators_eq_span_two_basis hab hcop]⟩
/-- Concrete verification of the $p_1 = 2 = 1^2 + 1^2$, $p_2 = 5 = 1^2 + 2^2$, $q = 10$
Gaussian-integer CRT construction: $(a, b) = (-1, 3)$,
$\langle (-1, 3) \bmod 10 \rangle = \langle (3, 1) \bmod 10 \rangle$,
$\mathrm{crtCode}\ ![2, 5]\ \mathcal{C} = \langle (3, 1) \bmod 10 \rangle$,
$d_{\min}(\mathcal{C}) = \sqrt{10}$, and
$\Lambda' = \mathrm{span}_{\mathbb{Z}}\{(-1, 3), (-3, -1)\}$. -/
theorem example3_gaussian_crt :
    gaussianProdRe 1 1 1 2 = -1 ∧ gaussianProdIm 1 1 1 2 = 3 ∧
      cyclicGeneratorCode 10 ![-1, 3] = cyclicGeneratorCode 10 ![3, 1] ∧
      crtCode ![2, 5]
        (fun j : Fin 2 ↦ cyclicGeneratorCode (![2, 5] j) (![![1, 1], ![1, 2]] j)) =
        cyclicGeneratorCode (prodMod ![2, 5]) ![3, 1] ∧
      codeMinDist (cyclicGeneratorCode 10 ![3, 1]) = Real.sqrt 10 ∧
      constructionALattice (cyclicGeneratorCode 10 ![-1, 3]) =
        (Submodule.span ℤ ({![-1, 3], ![-3, -1]} : Set (Fin 2 → ℤ))).map intToEuclidean := by
  have hcrt := crtCode_gaussianProd (p₁ := 2) (p₂ := 5) (by decide) (by decide) (by decide)
    (a₁ := 1) (b₁ := 1) (a₂ := 1) (b₂ := 2) (by decide) (by decide)
  have hprod10 : prodMod ![2, 5] = 10 := by rw [prodMod_def]; decide
  have hunit7 : IsUnit (7 : ZMod (prodMod ![2, 5])) :=
    isUnit_iff_exists_inv.mpr ⟨(3 : ZMod (prodMod ![2, 5])), by rw [hprod10]; decide⟩
  have h10_eq_prod : cyclicGeneratorCode (prodMod ![2, 5]) ![-1, 3] =
      cyclicGeneratorCode (prodMod ![2, 5]) ![3, 1] :=
    cyclicGeneratorCode_eq_of_isUnit_smul hunit7 (by rw [hprod10]; decide)
  have h10_eq : cyclicGeneratorCode 10 ![-1, 3] = cyclicGeneratorCode 10 ![3, 1] :=
    hprod10 ▸ h10_eq_prod
  have hmin10 : codeMinDist (cyclicGeneratorCode 10 ![3, 1]) = Real.sqrt 10 := by
    simp [codeMinDist_cyclicGeneratorCode (q := 10) (by decide) (x := ![3, 1]) (by decide)]
  have hcop : IsCoprime (-1 : ℤ) (3 : ℤ) := ⟨-1, 0, by ring⟩
  have hbasis := (constructionALattice_gaussian_eq_span_basis (q := 10) (a := -1) (b := 3)
    (by decide) hcop).2
  exact ⟨by decide, by decide, h10_eq, hcrt.2.2.trans h10_eq_prod, hmin10, hbasis⟩
end TwoSquareGaussianConstruction

/-! ### Section 2: Gaussian Ideal Lattices, Coprimality, and Containment -/
section GaussianIdealLattices
/-- If $a^2 + b^2 = p$ for a prime $p$, then $a$ and $b$ are coprime in $\mathbb{Z}$. -/
theorem isCoprime_of_sq_add_sq_prime {p : ℕ} (hp : Nat.Prime p) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (p : ℤ)) : IsCoprime a b := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  set d : ℕ := Int.gcd a b
  have hd_sq : d ^ 2 ∣ p := by
    have hd_sum : ((d ^ 2 : ℕ) : ℤ) ∣ a ^ 2 + b ^ 2 := by
      push_cast; exact dvd_add (pow_dvd_pow_of_dvd (Int.gcd_dvd_left a b) 2)
        (pow_dvd_pow_of_dvd (Int.gcd_dvd_right a b) 2)
    rw [hab] at hd_sum; exact Int.natCast_dvd_natCast.mp hd_sum
  have hd_le : d * d ≤ p := Nat.le_of_dvd hp.pos (by simpa [sq] using hd_sq)
  have hd_dvd : d ∣ p := dvd_trans (dvd_pow_self d (by decide)) hd_sq
  rcases hp.eq_one_or_self_of_dvd d hd_dvd with hd1 | hdp
  · exact hd1
  · subst hdp; nlinarith [hp.one_lt]
/-- For distinct primes $p_1 = a_1^2 + b_1^2$ and $p_2 = a_2^2 + b_2^2$, the Gaussian product
components $(a, b) = (a_1 a_2 - b_1 b_2, a_2 b_1 + a_1 b_2)$ are coprime in $\mathbb{Z}$. -/
theorem isCoprime_gaussianProd {p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hne : p₁ ≠ p₂) {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = (p₁ : ℤ)) (h₂ : a₂ ^ 2 + b₂ ^ 2 = (p₂ : ℤ)) :
    IsCoprime (gaussianProdRe a₁ b₁ a₂ b₂) (gaussianProdIm a₁ b₁ a₂ b₂) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  set a : ℤ := gaussianProdRe a₁ b₁ a₂ b₂; set b : ℤ := gaussianProdIm a₁ b₁ a₂ b₂
  set d : ℕ := Int.gcd a b
  have hab : a ^ 2 + b ^ 2 = ((p₁ * p₂ : ℕ) : ℤ) := by
    rw [Nat.cast_mul, ← h₁, ← h₂]; exact sq_add_sq_gaussianProd a₁ b₁ a₂ b₂
  have hd_sq : d ^ 2 ∣ p₁ * p₂ := by
    have hd_sum : ((d ^ 2 : ℕ) : ℤ) ∣ a ^ 2 + b ^ 2 := by
      push_cast; exact dvd_add (pow_dvd_pow_of_dvd (Int.gcd_dvd_left a b) 2)
        (pow_dvd_pow_of_dvd (Int.gcd_dvd_right a b) 2)
    rw [hab] at hd_sum; exact Int.natCast_dvd_natCast.mp hd_sum
  by_contra hd1
  obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hd1
  have hr_sq : r * r ∣ p₁ * p₂ := by
    simpa [sq] using dvd_trans (pow_dvd_pow_of_dvd hr_dvd 2) hd_sq
  rcases hr_prime.dvd_mul.mp (dvd_trans (dvd_mul_right r r) hr_sq) with hr₁ | hr₂
  · have hreq : r = p₁ := (hp₁.eq_one_or_self_of_dvd r hr₁).resolve_left hr_prime.ne_one
    subst r
    have hp12 : p₁ ∣ p₂ := (Nat.mul_dvd_mul_iff_left hp₁.pos).mp hr_sq
    exact hne ((hp₂.eq_one_or_self_of_dvd p₁ hp12).resolve_left hp₁.ne_one)
  · have hreq : r = p₂ := (hp₂.eq_one_or_self_of_dvd r hr₂).resolve_left hr_prime.ne_one
    subst r
    have hp21 : p₂ ∣ p₁ := (Nat.mul_dvd_mul_iff_right hp₂.pos).mp hr_sq
    exact hne ((hp₁.eq_one_or_self_of_dvd p₂ hp21).resolve_left hp₂.ne_one).symm
/-- The Gaussian ideal lattice $\Lambda_{a,b} = \mathrm{span}_{\mathbb{Z}}\{(a, b), (-b, a)\}$
in $\mathbb{R}^2$, corresponding to the principal ideal $(a + bi)\mathbb{Z}[i]$ in $\mathbb{Z}[i]$
under $\mathbb{Z}[i] \cong \mathbb{Z}^2$. -/
def gaussianIdealLattice (a b : ℤ) : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  (Submodule.span ℤ ({![a, b], ![-b, a]} : Set (Fin 2 → ℤ))).map intToEuclidean
/-- Definitional unfolding of `gaussianIdealLattice`. -/
theorem gaussianIdealLattice_def (a b : ℤ) :
    gaussianIdealLattice a b =
      (Submodule.span ℤ ({![a, b], ![-b, a]} : Set (Fin 2 → ℤ))).map intToEuclidean := by rfl
/-- Membership characterization for `gaussianIdealLattice`: a vector belongs to $\Lambda_{a,b}$
iff it is `intToEuclidean ![u * a - v * b, u * b + v * a]` for some $u, v \in \mathbb{Z}$. -/
@[simp, grind =]
theorem mem_gaussianIdealLattice_iff {a b : ℤ} {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ gaussianIdealLattice a b ↔
      ∃ u v : ℤ, w = intToEuclidean ![u * a - v * b, u * b + v * a] := by
  rw [gaussianIdealLattice_def, Submodule.mem_map]; constructor
  · rintro ⟨z, hz, rfl⟩
    have hcomb : ∀ x ∈ Submodule.span ℤ ({![a, b], ![-b, a]} : Set (Fin 2 → ℤ)),
        ∃ u v : ℤ, x = ![u * a - v * b, u * b + v * a] := by
      intro x hx; refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ (rfl | rfl)
        · exact ⟨1, 0, fin2_int_ext (by simp) (by simp)⟩
        · exact ⟨0, 1, fin2_int_ext (by simp) (by simp)⟩
      · exact ⟨0, 0, fin2_int_ext (by simp) (by simp)⟩
      · rintro _ _ _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
        exact ⟨u₁ + u₂, v₁ + v₂, fin2_int_ext (by dsimp; ring) (by dsimp; ring)⟩
      · rintro k _ _ ⟨u, v, rfl⟩
        exact ⟨k * u, k * v, fin2_int_ext (by dsimp; ring) (by dsimp; ring)⟩
    obtain ⟨u, v, rfl⟩ := hcomb z hz; exact ⟨u, v, rfl⟩
  · rintro ⟨u, v, rfl⟩
    refine ⟨![u * a - v * b, u * b + v * a], ?_, rfl⟩
    have heq : (![u * a - v * b, u * b + v * a] : Fin 2 → ℤ) = u • ![a, b] + v • ![-b, a] :=
      fin2_int_ext (by simp [sub_eq_add_neg]) (by simp)
    rw [heq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ u (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ v (Submodule.subset_span (by simp)))
/-- `gaussianIdealLattice a b` is the image of the principal ideal `(a + b i) ℤ[i]` under
`gaussianIntToEuclidean`. -/
theorem gaussianIdealLattice_eq_map_idealSpan (a b : ℤ) :
    gaussianIdealLattice a b =
      ((Ideal.span {(⟨a, b⟩ : GaussianInt)}).toAddSubgroup.toIntSubmodule).map
        gaussianIntToEuclidean := by
  ext w; rw [mem_gaussianIdealLattice_iff, Submodule.mem_map]; constructor
  · rintro ⟨u, v, rfl⟩
    refine ⟨(⟨a, b⟩ : GaussianInt) * ⟨u, v⟩, ?_, ?_⟩
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · rw [gaussianIntToEuclidean_apply]
      exact congrArg intToEuclidean (fin2_int_ext (by simp; ring) (by simp; ring))
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hz
    refine ⟨c.re, c.im, ?_⟩
    rw [gaussianIntToEuclidean_apply]
    exact congrArg intToEuclidean (fin2_int_ext (by simp; ring) (by simp; ring))
/-- The orthogonal vectors `(a, b)` and `(-b, a)` are $\mathbb{Z}$-linearly independent
whenever $a^2 + b^2 \ne 0$. -/
theorem linearIndependent_gaussianIdealLattice_basis {a b : ℤ} (hab : a ^ 2 + b ^ 2 ≠ 0) :
    LinearIndependent ℤ ![intToEuclidean ![a, b], intToEuclidean ![-b, a]] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have habR : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hab
  have h0 : (g 0 : ℝ) * a + (g 1 : ℝ) * (-b) = 0 := by
    simpa [Fin.sum_univ_two, intToEuclidean_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hg
  have h1 : (g 0 : ℝ) * b + (g 1 : ℝ) * a = 0 := by
    simpa [Fin.sum_univ_two, intToEuclidean_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hg
  intro i; fin_cases i
  · have hmul : ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (g 0 : ℝ) = 0 := by
      linear_combination (a : ℝ) * h0 + (b : ℝ) * h1
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left habR)
  · have hmul : ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (g 1 : ℝ) = 0 := by
      linear_combination -(b : ℝ) * h0 + (a : ℝ) * h1
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left habR)
/-- Explicit $\mathbb{Z}$-basis $\{(a, b), (-b, a)\}$ of `gaussianIdealLattice a b`
whenever $a^2 + b^2 \ne 0$. -/
def gaussianIdealLatticeBasis {a b : ℤ} (hab : a ^ 2 + b ^ 2 ≠ 0) :
    Module.Basis (Fin 2) ℤ (gaussianIdealLattice a b) :=
  let v : Fin 2 → gaussianIdealLattice a b :=
    ![⟨intToEuclidean ![a, b], mem_gaussianIdealLattice_iff.mpr
          ⟨1, 0, congrArg intToEuclidean (fin2_int_ext (by ring) (by ring))⟩⟩,
      ⟨intToEuclidean ![-b, a], mem_gaussianIdealLattice_iff.mpr
          ⟨0, 1, congrArg intToEuclidean (fin2_int_ext (by ring) (by ring))⟩⟩]
  Module.Basis.mk (v := v)
    (by
      have hcomp : (gaussianIdealLattice a b).subtype ∘ v =
          ![intToEuclidean ![a, b], intToEuclidean ![-b, a]] := by ext i; fin_cases i <;> rfl
      exact LinearIndependent.of_comp (gaussianIdealLattice a b).subtype
        (hcomp.symm ▸ linearIndependent_gaussianIdealLattice_basis hab))
    (by
      rintro ⟨w, hw⟩ _; obtain ⟨u, t, rfl⟩ := mem_gaussianIdealLattice_iff.mp hw
      have heq : (⟨intToEuclidean ![u * a - t * b, u * b + t * a], hw⟩ :
          gaussianIdealLattice a b) = u • v 0 + t • v 1 := by
        apply Subtype.ext
        change intToEuclidean ![u * a - t * b, u * b + t * a] =
          u • intToEuclidean ![a, b] + t • intToEuclidean ![-b, a]
        rw [← map_smul, ← map_smul, ← map_add]
        exact congrArg intToEuclidean (fin2_int_ext (by simp [sub_eq_add_neg]) (by simp))
      rw [heq]; exact Submodule.add_mem _ (Submodule.smul_mem _ u (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ t (Submodule.subset_span ⟨1, rfl⟩)))
/-- First basis vector of `gaussianIdealLatticeBasis` is `(a, b)`. -/
@[simp]
theorem gaussianIdealLatticeBasis_zero {a b : ℤ} (hab : a ^ 2 + b ^ 2 ≠ 0) :
    (gaussianIdealLatticeBasis hab 0 : EuclideanSpace ℝ (Fin 2)) = intToEuclidean ![a, b] := by
  simp [gaussianIdealLatticeBasis]
/-- Second basis vector of `gaussianIdealLatticeBasis` is `(-b, a)`. -/
@[simp]
theorem gaussianIdealLatticeBasis_one {a b : ℤ} (hab : a ^ 2 + b ^ 2 ≠ 0) :
    (gaussianIdealLatticeBasis hab 1 : EuclideanSpace ℝ (Fin 2)) = intToEuclidean ![-b, a] := by
  simp [gaussianIdealLatticeBasis]
/-- The Gaussian ideal lattices $\Lambda_{-1,3}$ and $\Lambda_{3,1}$ coincide since
$-1 + 3i = i(3 + i)$ in $\mathbb{Z}[i]$, linking the orthogonal basis $\{(3, 1), (-1, 3)\}$ to
$\{(-1, 3), (-3, -1)\}$. -/
theorem gaussianIdealLattice_neg_one_three_eq :
    gaussianIdealLattice (-1) 3 = gaussianIdealLattice 3 1 := by
  ext w; simp only [mem_gaussianIdealLattice_iff]; constructor
  · rintro ⟨u, v, rfl⟩; exact ⟨-v, u, congrArg intToEuclidean (fin2_int_ext (by ring) (by ring))⟩
  · rintro ⟨u, v, rfl⟩; exact ⟨v, -u, congrArg intToEuclidean (fin2_int_ext (by ring) (by ring))⟩
/-- Every Gaussian ideal lattice $\Lambda_{a,b}$ is a sublattice of $\mathbb{Z}^2$. -/
theorem gaussianIdealLattice_le_stdEuclideanLattice (a b : ℤ) :
    gaussianIdealLattice a b ≤ stdEuclideanLattice 2 := by
  intro w hw; obtain ⟨u, v, rfl⟩ := mem_gaussianIdealLattice_iff.mp hw
  rw [← range_intToEuclidean_eq_stdEuclideanLattice]; exact ⟨_, rfl⟩
/-- For any $a, b \in \mathbb{Z}$, $(a^2 + b^2)\mathbb{Z}^2 \le \Lambda_{a,b}$. -/
theorem smul_sq_add_sq_stdEuclideanLattice_le_gaussianIdealLattice (a b : ℤ) :
    ((a ^ 2 + b ^ 2 : ℤ) : ℝ) • stdEuclideanLattice 2 ≤ gaussianIdealLattice a b := by
  intro w hw; rw [Submodule.mem_smul_pointwise_iff_exists] at hw; obtain ⟨y, hy, rfl⟩ := hw
  rw [← range_intToEuclidean_eq_stdEuclideanLattice, LinearMap.mem_range] at hy
  obtain ⟨z, rfl⟩ := hy; rw [mem_gaussianIdealLattice_iff]
  refine ⟨a * z 0 + b * z 1, -b * z 0 + a * z 1, euclideanSpace_fin2_ext ?_ ?_⟩ <;>
    simp [intToEuclidean_apply] <;> ring
/-- Discrete topology on `gaussianIdealLattice a b`, inherited from $\mathbb{Z}^2$. -/
instance instDiscreteTopologyGaussianIdealLattice (a b : ℤ) :
    DiscreteTopology (gaussianIdealLattice a b) :=
  have hle := gaussianIdealLattice_le_stdEuclideanLattice a b
  DiscreteTopology.of_continuous_injective
    (continuous_subtype_val.subtype_mk fun x ↦ hle x.2) (Submodule.inclusion_injective hle)
/-- Whenever $a^2 + b^2 \ne 0$, `gaussianIdealLattice a b` is a full-rank $\mathbb{Z}$-lattice
in $\mathbb{R}^2$. -/
theorem isZLattice_gaussianIdealLattice {a b : ℤ} (hab : a ^ 2 + b ^ 2 ≠ 0) :
    IsZLattice ℝ (gaussianIdealLattice a b) := by
  have : NeZero (((a ^ 2 + b ^ 2 : ℤ) : ℝ)) := ⟨Int.cast_ne_zero.mpr hab⟩
  exact ⟨eq_top_iff.mpr (IsZLattice.span_top (K := ℝ)
    (L := (((a ^ 2 + b ^ 2 : ℤ) : ℝ)) • stdEuclideanLattice 2) ▸
      Submodule.span_mono (smul_sq_add_sq_stdEuclideanLattice_le_gaussianIdealLattice a b))⟩
/-- Typeclass instance witnessing `IsZLattice ℝ (gaussianIdealLattice a b)` when
`NeZero (a ^ 2 + b ^ 2)`. -/
instance instIsZLatticeGaussianIdealLattice (a b : ℤ) [NeZero (a ^ 2 + b ^ 2)] :
    IsZLattice ℝ (gaussianIdealLattice a b) :=
  isZLattice_gaussianIdealLattice (NeZero.ne (a ^ 2 + b ^ 2))
/-- When $a^2 + b^2 = q$ and $\gcd(a, b) = 1$, the Gaussian ideal lattice $\Lambda_{a,b}$
coincides with the Construction A lattice $\Lambda_A(\langle (a, b) \bmod q \rangle)$. -/
theorem gaussianIdealLattice_eq_constructionALattice {q : ℕ} {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (q : ℤ)) (hcop : IsCoprime a b) :
    gaussianIdealLattice a b = constructionALattice (cyclicGeneratorCode q ![a, b]) :=
  (constructionALattice_gaussian_eq_span_basis hab hcop).2.symm
/-- The Gaussian product ideal lattice $\Lambda'$ is contained in $\Lambda_1$. -/
theorem gaussianIdealLattice_prod_le_left (a₁ b₁ a₂ b₂ : ℤ) :
    gaussianIdealLattice (gaussianProdRe a₁ b₁ a₂ b₂) (gaussianProdIm a₁ b₁ a₂ b₂) ≤
      gaussianIdealLattice a₁ b₁ := by
  intro w hw; obtain ⟨u, v, rfl⟩ := mem_gaussianIdealLattice_iff.mp hw
  rw [mem_gaussianIdealLattice_iff]
  refine ⟨u * a₂ - v * b₂, u * b₂ + v * a₂, congrArg intToEuclidean (fin2_int_ext ?_ ?_)⟩ <;>
    simp only [gaussianProdRe_def, gaussianProdIm_def, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> ring
/-- The Gaussian product ideal lattice $\Lambda'$ is contained in $\Lambda_2$. -/
theorem gaussianIdealLattice_prod_le_right (a₁ b₁ a₂ b₂ : ℤ) :
    gaussianIdealLattice (gaussianProdRe a₁ b₁ a₂ b₂) (gaussianProdIm a₁ b₁ a₂ b₂) ≤
      gaussianIdealLattice a₂ b₂ := by
  rw [gaussianProdRe_comm, gaussianProdIm_comm]
  exact gaussianIdealLattice_prod_le_left a₂ b₂ a₁ b₁
private theorem smul_right_mem_gaussianIdealLattice_prod {p₂ : ℕ} {a₁ b₁ a₂ b₂ : ℤ}
    (h₂ : a₂ ^ 2 + b₂ ^ 2 = (p₂ : ℤ)) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ gaussianIdealLattice a₁ b₁) :
    (p₂ : ℤ) • w ∈
      gaussianIdealLattice (gaussianProdRe a₁ b₁ a₂ b₂) (gaussianProdIm a₁ b₁ a₂ b₂) := by
  obtain ⟨u₁, v₁, rfl⟩ := mem_gaussianIdealLattice_iff.mp hw
  rw [mem_gaussianIdealLattice_iff]
  have h₂R : (a₂ : ℝ) ^ 2 + (b₂ : ℝ) ^ 2 = (p₂ : ℝ) := by exact_mod_cast h₂
  refine ⟨a₂ * u₁ + b₂ * v₁, a₂ * v₁ - b₂ * u₁, euclideanSpace_fin2_ext ?_ ?_⟩
  · simp [intToEuclidean_apply, gaussianProdRe_def, gaussianProdIm_def]
    linear_combination -(u₁ * a₁ - v₁ * b₁ : ℝ) * h₂R
  · simp [intToEuclidean_apply, gaussianProdRe_def, gaussianProdIm_def]
    linear_combination -(u₁ * b₁ + v₁ * a₁ : ℝ) * h₂R
private theorem smul_left_mem_gaussianIdealLattice_prod {p₁ : ℕ} {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = (p₁ : ℤ)) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ gaussianIdealLattice a₂ b₂) :
    (p₁ : ℤ) • w ∈
      gaussianIdealLattice (gaussianProdRe a₁ b₁ a₂ b₂) (gaussianProdIm a₁ b₁ a₂ b₂) := by
  rw [gaussianProdRe_comm, gaussianProdIm_comm]
  exact smul_right_mem_gaussianIdealLattice_prod h₁ hw
/-- When $p_1 = a_1^2 + b_1^2$ and $p_2 = a_2^2 + b_2^2$ are coprime,
$\Lambda_1 \cap \Lambda_2 = \Lambda'$. -/
theorem gaussianIdealLattice_inf_eq_prod {p₁ p₂ : ℕ} (hcop : Nat.Coprime p₁ p₂)
    {a₁ b₁ a₂ b₂ : ℤ} (h₁ : a₁ ^ 2 + b₁ ^ 2 = (p₁ : ℤ)) (h₂ : a₂ ^ 2 + b₂ ^ 2 = (p₂ : ℤ)) :
    gaussianIdealLattice a₁ b₁ ⊓ gaussianIdealLattice a₂ b₂ =
      gaussianIdealLattice (gaussianProdRe a₁ b₁ a₂ b₂) (gaussianProdIm a₁ b₁ a₂ b₂) := by
  refine le_antisymm ?_
    (le_inf (gaussianIdealLattice_prod_le_left a₁ b₁ a₂ b₂)
      (gaussianIdealLattice_prod_le_right a₁ b₁ a₂ b₂))
  intro w ⟨hw₁, hw₂⟩
  have hbez : (p₁ : ℤ) * Int.gcdA p₁ p₂ + (p₂ : ℤ) * Int.gcdB p₁ p₂ = 1 := by
    rw [← Int.gcd_eq_gcd_ab]; have hgcd : Int.gcd (p₁ : ℤ) (p₂ : ℤ) = 1 := hcop.gcd_eq_one
    rw [hgcd, Nat.cast_one]
  have hdecomp : w = Int.gcdA p₁ p₂ • ((p₁ : ℤ) • w) + Int.gcdB p₁ p₂ • ((p₂ : ℤ) • w) := by
    rw [smul_smul, smul_smul, ← add_smul]
    have hc : Int.gcdA p₁ p₂ * (p₁ : ℤ) + Int.gcdB p₁ p₂ * (p₂ : ℤ) = 1 := by linarith
    rw [hc, one_smul]
  rw [hdecomp]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (smul_left_mem_gaussianIdealLattice_prod h₁ hw₂))
    (Submodule.smul_mem _ _ (smul_right_mem_gaussianIdealLattice_prod h₂ hw₁))
/-- When $p_1 = a_1^2 + b_1^2$ and $p_2 = a_2^2 + b_2^2$ are coprime,
$\Lambda_1 + \Lambda_2 = \mathbb{Z}^2$. -/
theorem gaussianIdealLattice_sup_eq_stdEuclideanLattice {p₁ p₂ : ℕ} (hcop : Nat.Coprime p₁ p₂)
    {a₁ b₁ a₂ b₂ : ℤ} (h₁ : a₁ ^ 2 + b₁ ^ 2 = (p₁ : ℤ)) (h₂ : a₂ ^ 2 + b₂ ^ 2 = (p₂ : ℤ)) :
    gaussianIdealLattice a₁ b₁ ⊔ gaussianIdealLattice a₂ b₂ = stdEuclideanLattice 2 := by
  refine le_antisymm
    (sup_le (gaussianIdealLattice_le_stdEuclideanLattice a₁ b₁)
      (gaussianIdealLattice_le_stdEuclideanLattice a₂ b₂)) ?_
  intro z hz
  have hbez : (p₁ : ℤ) * Int.gcdA p₁ p₂ + (p₂ : ℤ) * Int.gcdB p₁ p₂ = 1 := by
    rw [← Int.gcd_eq_gcd_ab]; have hgcd : Int.gcd (p₁ : ℤ) (p₂ : ℤ) = 1 := hcop.gcd_eq_one
    rw [hgcd, Nat.cast_one]
  have hp₁z : (p₁ : ℤ) • z ∈ gaussianIdealLattice a₁ b₁ := by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← h₁]
    exact smul_sq_add_sq_stdEuclideanLattice_le_gaussianIdealLattice a₁ b₁
      (Submodule.smul_mem_pointwise_smul z _ _ hz)
  have hp₂z : (p₂ : ℤ) • z ∈ gaussianIdealLattice a₂ b₂ := by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← h₂]
    exact smul_sq_add_sq_stdEuclideanLattice_le_gaussianIdealLattice a₂ b₂
      (Submodule.smul_mem_pointwise_smul z _ _ hz)
  have hdecomp : z = Int.gcdA p₁ p₂ • ((p₁ : ℤ) • z) + Int.gcdB p₁ p₂ • ((p₂ : ℤ) • z) := by
    rw [smul_smul, smul_smul, ← add_smul]
    have hc : Int.gcdA p₁ p₂ * (p₁ : ℤ) + Int.gcdB p₁ p₂ * (p₂ : ℤ) = 1 := by linarith
    rw [hc, one_smul]
  rw [hdecomp]
  exact Submodule.add_mem_sup (Submodule.smul_mem _ _ hp₁z) (Submodule.smul_mem _ _ hp₂z)
end GaussianIdealLattices

/-! ### Section 3: Rotated-Scaled Similarity to the CRT Lattice Index Code -/
section GaussianSimilarity
/-- Orthogonal reflection-rotation $U : \mathbb{R}^2 \simeq_{\ell^2} \mathbb{R}^2$ given by
$U(u, v) = \bigl((a u + b v)/\sqrt{q},\, (b u - a v)/\sqrt{q}\bigr)$ when $a^2 + b^2 = q > 0$. -/
def gaussianConjRotIsometry {q : ℕ} (hq : 0 < q) {a b : ℤ} (hab : a ^ 2 + b ^ 2 = (q : ℤ)) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let s : ℝ := Real.sqrt (q : ℝ)
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hs_sq : s ^ 2 = (q : ℝ) := Real.sq_sqrt hqR.le
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hqR).ne'
  have habR : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (q : ℝ) := by exact_mod_cast hab
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![((a : ℝ) * x.ofLp 0 + (b : ℝ) * x.ofLp 1) / s,
      ((b : ℝ) * x.ofLp 0 - (a : ℝ) * x.ofLp 1) / s]
  have hf_invol : ∀ x : EuclideanSpace ℝ (Fin 2), f (f x) = x := fun x ↦ by
    refine euclideanSpace_fin2_ext ?_ ?_
    · change ((a : ℝ) * (((a : ℝ) * x.ofLp 0 + (b : ℝ) * x.ofLp 1) / s) +
          (b : ℝ) * (((b : ℝ) * x.ofLp 0 - (a : ℝ) * x.ofLp 1) / s)) / s = x.ofLp 0
      field_simp [hs_ne]; linear_combination x.ofLp 0 * (habR - hs_sq)
    · change ((b : ℝ) * (((a : ℝ) * x.ofLp 0 + (b : ℝ) * x.ofLp 1) / s) -
          (a : ℝ) * (((b : ℝ) * x.ofLp 0 - (a : ℝ) * x.ofLp 1) / s)) / s = x.ofLp 1
      field_simp [hs_ne]; linear_combination x.ofLp 1 * (habR - hs_sq)
  { toFun := f
    invFun := f
    left_inv := hf_invol
    right_inv := hf_invol
    map_add' := fun x y ↦ euclideanSpace_fin2_ext
      (by change ((a : ℝ) * (x.ofLp 0 + y.ofLp 0) + (b : ℝ) * (x.ofLp 1 + y.ofLp 1)) / s =
            ((a : ℝ) * x.ofLp 0 + (b : ℝ) * x.ofLp 1) / s +
              ((a : ℝ) * y.ofLp 0 + (b : ℝ) * y.ofLp 1) / s; ring)
      (by change ((b : ℝ) * (x.ofLp 0 + y.ofLp 0) - (a : ℝ) * (x.ofLp 1 + y.ofLp 1)) / s =
            ((b : ℝ) * x.ofLp 0 - (a : ℝ) * x.ofLp 1) / s +
              ((b : ℝ) * y.ofLp 0 - (a : ℝ) * y.ofLp 1) / s; ring)
    map_smul' := fun r x ↦ euclideanSpace_fin2_ext
      (by change ((a : ℝ) * (r * x.ofLp 0) + (b : ℝ) * (r * x.ofLp 1)) / s =
            r * (((a : ℝ) * x.ofLp 0 + (b : ℝ) * x.ofLp 1) / s); ring)
      (by change ((b : ℝ) * (r * x.ofLp 0) - (a : ℝ) * (r * x.ofLp 1)) / s =
            r * (((b : ℝ) * x.ofLp 0 - (a : ℝ) * x.ofLp 1) / s); ring)
    norm_map' := fun x ↦ by
      change ‖f x‖ = ‖x‖
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        change (((a : ℝ) * x.ofLp 0 + (b : ℝ) * x.ofLp 1) / s) ^ 2 +
            (((b : ℝ) * x.ofLp 0 - (a : ℝ) * x.ofLp 1) / s) ^ 2 =
            x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2
        field_simp [hs_ne]
        linear_combination (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * (habR - hs_sq)
      nlinarith [norm_nonneg (f x), norm_nonneg x] }
/-- First coordinate of `gaussianConjRotIsometry`. -/
@[simp, grind =]
theorem gaussianConjRotIsometry_apply_zero {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (q : ℤ)) (x : EuclideanSpace ℝ (Fin 2)) :
    (gaussianConjRotIsometry hq hab x).ofLp 0 =
      ((a : ℝ) * x.ofLp 0 + (b : ℝ) * x.ofLp 1) / Real.sqrt (q : ℝ) := by rfl
/-- Second coordinate of `gaussianConjRotIsometry`. -/
@[simp, grind =]
theorem gaussianConjRotIsometry_apply_one {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (q : ℤ)) (x : EuclideanSpace ℝ (Fin 2)) :
    (gaussianConjRotIsometry hq hab x).ofLp 1 =
      ((b : ℝ) * x.ofLp 0 - (a : ℝ) * x.ofLp 1) / Real.sqrt (q : ℝ) := by rfl
/-- `gaussianConjRotIsometry` is self-inverse. -/
@[simp]
theorem gaussianConjRotIsometry_symm {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (q : ℤ)) :
    (gaussianConjRotIsometry hq hab).symm = gaussianConjRotIsometry hq hab := by rfl
private theorem sqrt_smul_gaussianConjRotIsometry_apply_zero {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (q : ℤ)) (x : EuclideanSpace ℝ (Fin 2)) :
    (Real.sqrt (q : ℝ) • gaussianConjRotIsometry hq hab x).ofLp 0 =
      (a : ℝ) * x.ofLp 0 + (b : ℝ) * x.ofLp 1 := by
  have hs_ne : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne'
  simp only [PiLp.smul_apply, smul_eq_mul, gaussianConjRotIsometry_apply_zero]
  exact mul_div_cancel₀ _ hs_ne
private theorem sqrt_smul_gaussianConjRotIsometry_apply_one {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (q : ℤ)) (x : EuclideanSpace ℝ (Fin 2)) :
    (Real.sqrt (q : ℝ) • gaussianConjRotIsometry hq hab x).ofLp 1 =
      (b : ℝ) * x.ofLp 0 - (a : ℝ) * x.ofLp 1 := by
  have hs_ne : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne'
  simp only [PiLp.smul_apply, smul_eq_mul, gaussianConjRotIsometry_apply_one]
  exact mul_div_cancel₀ _ hs_ne
private theorem sqrt_smul_gaussianConjRotIsometry_comp_self {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (q : ℤ)) (x : EuclideanSpace ℝ (Fin 2)) :
    Real.sqrt (q : ℝ) • gaussianConjRotIsometry hq hab
      (Real.sqrt (q : ℝ) • gaussianConjRotIsometry hq hab x) = (q : ℝ) • x := by
  rw [map_smul, smul_smul, Real.mul_self_sqrt (Nat.cast_nonneg q)]
  exact congrArg ((q : ℝ) • ·) ((gaussianConjRotIsometry hq hab).symm_apply_apply x)
private def gaussianSimilarityLinearEquiv {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (q : ℤ)) (c : ℝ) (hc : c ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (gaussianConjRotIsometry hq hab).toLinearEquiv.trans
    { toFun := fun v ↦ c • v
      map_add' := smul_add c
      map_smul' := fun r v ↦ smul_comm c r v
      invFun := fun v ↦ c⁻¹ • v
      left_inv := fun v ↦ inv_smul_smul₀ hc v
      right_inv := fun v ↦ smul_inv_smul₀ hc v }
private theorem gaussianSimilarityLinearEquiv_apply {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (q : ℤ)) (c : ℝ) (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    gaussianSimilarityLinearEquiv hq hab c hc v = c • gaussianConjRotIsometry hq hab v := rfl
private theorem sqrt_smul_gaussianConjRotIsometry_image_std {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (q : ℤ)) :
    (fun v ↦ Real.sqrt (q : ℝ) • gaussianConjRotIsometry hq hab v) ''
      (stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) =
      (gaussianIdealLattice a b : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext w; simp only [Set.mem_image, SetLike.mem_coe, mem_gaussianIdealLattice_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← range_intToEuclidean_eq_stdEuclideanLattice, LinearMap.mem_range] at hx
    obtain ⟨z, rfl⟩ := hx
    refine ⟨z 0, -z 1, euclideanSpace_fin2_ext ?_ ?_⟩
    · rw [sqrt_smul_gaussianConjRotIsometry_apply_zero]; simp [intToEuclidean_apply]; ring
    · rw [sqrt_smul_gaussianConjRotIsometry_apply_one]; simp [intToEuclidean_apply]; ring
  · rintro ⟨u, v, rfl⟩
    refine ⟨intToEuclidean ![u, -v], ?_, euclideanSpace_fin2_ext ?_ ?_⟩
    · rw [← range_intToEuclidean_eq_stdEuclideanLattice]; exact ⟨_, rfl⟩
    · rw [sqrt_smul_gaussianConjRotIsometry_apply_zero]; simp [intToEuclidean_apply]; ring
    · rw [sqrt_smul_gaussianConjRotIsometry_apply_one]; simp [intToEuclidean_apply]; ring
private theorem sqrt_smul_gaussianConjRotIsometry_image_ideal {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (q : ℤ)) :
    (fun v ↦ Real.sqrt (q : ℝ) • gaussianConjRotIsometry hq hab v) ''
      (gaussianIdealLattice a b : Set (EuclideanSpace ℝ (Fin 2))) =
      (((q : ℝ) • stdEuclideanLattice 2 : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [← sqrt_smul_gaussianConjRotIsometry_image_std hq hab, ← Set.image_comp]
  have hcomp : ((fun v ↦ Real.sqrt (q : ℝ) • gaussianConjRotIsometry hq hab v) ∘
      (fun v ↦ Real.sqrt (q : ℝ) • gaussianConjRotIsometry hq hab v)) = fun v ↦ (q : ℝ) • v :=
    funext (sqrt_smul_gaussianConjRotIsometry_comp_self hq hab)
  rw [hcomp]; ext w; simp
/-- Every Gaussian ideal lattice $\Lambda_{a,b}$ with $a^2 + b^2 = q > 0$ is similar to
$\mathbb{Z}^2$ via scaling by $\sqrt{q}$ and the orthogonal map `gaussianConjRotIsometry`. -/
theorem areSimilar_gaussianIdealLattice_stdEuclideanLattice {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (q : ℤ)) :
    ZLattice.AreSimilar (gaussianIdealLattice a b) (stdEuclideanLattice 2) := by
  rw [ZLattice.areSimilar_iff]
  refine ⟨Real.sqrt (q : ℝ), Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq),
    gaussianConjRotIsometry hq hab, ?_⟩
  rw [← sqrt_smul_gaussianConjRotIsometry_image_std hq hab]
  ext w; simp [Set.mem_smul_set]
private theorem isUnit_natCast_zmod_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    IsUnit (m : ZMod n) := by
  have hgcd : Int.gcd (m : ℤ) (n : ℤ) = 1 := hcop.gcd_eq_one
  have hbez : (m : ℤ) * Int.gcdA m n + (n : ℤ) * Int.gcdB m n = 1 := by
    rw [← Int.gcd_eq_gcd_ab, hgcd, Nat.cast_one]
  refine isUnit_iff_exists_inv.mpr ⟨(Int.gcdA m n : ZMod n), ?_⟩
  have hcast := congrArg (Int.cast : ℤ → ZMod n) hbez
  push_cast at hcast; rw [ZMod.natCast_self, zero_mul, add_zero] at hcast; exact hcast
private theorem crtSubcodeLattice_two_singleton_zero {p₁ p₂ : ℕ} (hcop : Nat.Coprime p₁ p₂)
    (C : ∀ j : Fin 2, Submodule (ZMod (![p₁, p₂] j)) (Fin 2 → ZMod (![p₁, p₂] j))) :
    crtSubcodeLattice ![p₁, p₂] C {0} = (p₁ : ℝ) • constructionALattice (C 1) := by
  have hunit : IsUnit (p₁ : ZMod p₂) := isUnit_natCast_zmod_of_coprime hcop
  ext v; rw [crtSubcodeLattice_def, mem_constructionALattice_iff,
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨z, hz, rfl⟩; rw [mem_crtSubcodeZero_iff] at hz
    have hdvd : ∀ i : Fin 2, (p₁ : ℤ) ∣ z i := fun i ↦ by
      have h0 := congrFun (hz.1 0 (Finset.mem_singleton_self 0)) i
      rw [crtProj_intCast] at h0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (z i) p₁).mp h0
    choose y hy using hdvd
    have hyC : (fun i ↦ (y i : ZMod p₂)) ∈ C 1 := by
      have h1 := hz.2 1 (by decide); rw [crtProj_intCast] at h1
      obtain ⟨u, hu⟩ := hunit
      have hsmul : (fun i : Fin 2 ↦ (z i : ZMod p₂)) =
          (u : ZMod p₂) • fun i : Fin 2 ↦ (y i : ZMod p₂) := by ext i; simp [hy i, hu]
      let C₁ : Submodule (ZMod p₂) (Fin 2 → ZMod p₂) := C 1
      change (fun i ↦ (z i : ZMod p₂)) ∈ C₁ at h1
      rw [hsmul] at h1
      have hmul := C₁.smul_mem (↑u⁻¹ : ZMod p₂) h1
      have hcancel : (↑u⁻¹ : ZMod p₂) • (↑u : ZMod p₂) • (fun i : Fin 2 ↦ (y i : ZMod p₂)) =
          fun i ↦ (y i : ZMod p₂) := by ext i; simp
      rwa [hcancel] at hmul
    exact ⟨intToEuclidean y, (intToEuclidean_mem_constructionALattice_iff y).mpr hyC,
      by ext i; simp [hy i]⟩
  · rintro ⟨w, hw, rfl⟩; obtain ⟨y, hy, rfl⟩ := mem_constructionALattice_iff.mp hw
    refine ⟨fun i ↦ (p₁ : ℤ) * y i, ?_, by ext i; simp⟩
    rw [mem_crtSubcodeZero_iff]; refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hj0 : j = 0 := Finset.mem_singleton.mp hj; subst hj0
      rw [crtProj_intCast]; ext i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p₁).mpr (dvd_mul_right _ _)
    · have hj1 : j = 1 := by fin_cases j <;> [exact (hj (Finset.mem_singleton_self 0)).elim; rfl]
      subst hj1; rw [crtProj_intCast]
      change (fun i ↦ (((p₁ : ℤ) * y i : ℤ) : ZMod p₂)) ∈ C 1
      have hsmul : (fun i : Fin 2 ↦ (((p₁ : ℤ) * y i : ℤ) : ZMod p₂)) =
          (p₁ : ZMod p₂) • fun i ↦ (y i : ZMod p₂) := by ext i; simp
      rw [hsmul]; exact (C 1).smul_mem _ hy
private theorem crtSubcodeLattice_two_singleton_one {p₁ p₂ : ℕ} (hcop : Nat.Coprime p₁ p₂)
    (C : ∀ j : Fin 2, Submodule (ZMod (![p₁, p₂] j)) (Fin 2 → ZMod (![p₁, p₂] j))) :
    crtSubcodeLattice ![p₁, p₂] C {1} = (p₂ : ℝ) • constructionALattice (C 0) := by
  have hunit : IsUnit (p₂ : ZMod p₁) := isUnit_natCast_zmod_of_coprime hcop.symm
  ext v; rw [crtSubcodeLattice_def, mem_constructionALattice_iff,
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨z, hz, rfl⟩; rw [mem_crtSubcodeZero_iff] at hz
    have hdvd : ∀ i : Fin 2, (p₂ : ℤ) ∣ z i := fun i ↦ by
      have h1 := congrFun (hz.1 1 (Finset.mem_singleton_self 1)) i
      rw [crtProj_intCast] at h1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (z i) p₂).mp h1
    choose y hy using hdvd
    have hyC : (fun i ↦ (y i : ZMod p₁)) ∈ C 0 := by
      have h0 := hz.2 0 (by decide); rw [crtProj_intCast] at h0
      obtain ⟨u, hu⟩ := hunit
      have hsmul : (fun i : Fin 2 ↦ (z i : ZMod p₁)) =
          (u : ZMod p₁) • fun i : Fin 2 ↦ (y i : ZMod p₁) := by ext i; simp [hy i, hu]
      let C₀ : Submodule (ZMod p₁) (Fin 2 → ZMod p₁) := C 0
      change (fun i ↦ (z i : ZMod p₁)) ∈ C₀ at h0
      rw [hsmul] at h0
      have hmul := C₀.smul_mem (↑u⁻¹ : ZMod p₁) h0
      have hcancel : (↑u⁻¹ : ZMod p₁) • (↑u : ZMod p₁) • (fun i : Fin 2 ↦ (y i : ZMod p₁)) =
          fun i ↦ (y i : ZMod p₁) := by ext i; simp
      rwa [hcancel] at hmul
    exact ⟨intToEuclidean y, (intToEuclidean_mem_constructionALattice_iff y).mpr hyC,
      by ext i; simp [hy i]⟩
  · rintro ⟨w, hw, rfl⟩; obtain ⟨y, hy, rfl⟩ := mem_constructionALattice_iff.mp hw
    refine ⟨fun i ↦ (p₂ : ℤ) * y i, ?_, by ext i; simp⟩
    rw [mem_crtSubcodeZero_iff]; refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hj1 : j = 1 := Finset.mem_singleton.mp hj; subst hj1
      rw [crtProj_intCast]; ext i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p₂).mpr (dvd_mul_right _ _)
    · have hj0 : j = 0 := by fin_cases j <;> [rfl; exact (hj (Finset.mem_singleton_self 1)).elim]
      subst hj0; rw [crtProj_intCast]
      change (fun i ↦ (((p₂ : ℤ) * y i : ℤ) : ZMod p₁)) ∈ C 0
      have hsmul : (fun i : Fin 2 ↦ (((p₂ : ℤ) * y i : ℤ) : ZMod p₁)) =
          (p₂ : ZMod p₁) • fun i ↦ (y i : ZMod p₁) := by ext i; simp
      rw [hsmul]; exact (C 0).smul_mem _ hy
private theorem sqrt_smul_gaussianConjRotIsometry_image_left {p₁ p₂ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = (p₁ : ℤ)) (h₂ : a₂ ^ 2 + b₂ ^ 2 = (p₂ : ℤ)) :
    let q := p₁ * p₂
    have hq : 0 < q := Nat.mul_pos hp₁ hp₂
    have hab : (gaussianProdRe a₁ b₁ a₂ b₂) ^ 2 + (gaussianProdIm a₁ b₁ a₂ b₂) ^ 2 = (q : ℤ) := by
      rw [sq_add_sq_gaussianProd, h₁, h₂, Nat.cast_mul]
    (fun v ↦ Real.sqrt (q : ℝ) • gaussianConjRotIsometry hq hab v) ''
      (gaussianIdealLattice a₁ b₁ : Set (EuclideanSpace ℝ (Fin 2))) =
      (((p₁ : ℝ) • gaussianIdealLattice a₂ b₂ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  dsimp only; set q := p₁ * p₂
  have hq : 0 < q := Nat.mul_pos hp₁ hp₂
  have hab : (gaussianProdRe a₁ b₁ a₂ b₂) ^ 2 + (gaussianProdIm a₁ b₁ a₂ b₂) ^ 2 = (q : ℤ) := by
    rw [sq_add_sq_gaussianProd, h₁, h₂, Nat.cast_mul]
  have h₁R : (a₁ : ℝ) ^ 2 + (b₁ : ℝ) ^ 2 = (p₁ : ℝ) := by exact_mod_cast h₁
  ext w; simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_smul_pointwise_iff_exists,
    mem_gaussianIdealLattice_iff]
  constructor
  · rintro ⟨_, ⟨u, v, rfl⟩, rfl⟩
    refine ⟨intToEuclidean ![u * a₂ - (-v) * b₂, u * b₂ + (-v) * a₂], ⟨u, -v, rfl⟩,
      euclideanSpace_fin2_ext ?_ ?_⟩
    · rw [sqrt_smul_gaussianConjRotIsometry_apply_zero]
      simp [intToEuclidean_apply, gaussianProdRe_def, gaussianProdIm_def]
      linear_combination -(u * a₂ + v * b₂ : ℝ) * h₁R
    · rw [sqrt_smul_gaussianConjRotIsometry_apply_one]
      simp [intToEuclidean_apply, gaussianProdRe_def, gaussianProdIm_def]
      linear_combination -(u * b₂ - v * a₂ : ℝ) * h₁R
  · rintro ⟨_, ⟨u, v, rfl⟩, rfl⟩
    refine ⟨intToEuclidean ![u * a₁ - (-v) * b₁, u * b₁ + (-v) * a₁], ⟨u, -v, rfl⟩,
      euclideanSpace_fin2_ext ?_ ?_⟩
    · rw [sqrt_smul_gaussianConjRotIsometry_apply_zero]
      simp [intToEuclidean_apply, gaussianProdRe_def, gaussianProdIm_def]
      linear_combination (u * a₂ - v * b₂ : ℝ) * h₁R
    · rw [sqrt_smul_gaussianConjRotIsometry_apply_one]
      simp [intToEuclidean_apply, gaussianProdRe_def, gaussianProdIm_def]
      linear_combination (u * b₂ + v * a₂ : ℝ) * h₁R
private theorem sqrt_smul_gaussianConjRotIsometry_image_right {p₁ p₂ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = (p₁ : ℤ)) (h₂ : a₂ ^ 2 + b₂ ^ 2 = (p₂ : ℤ)) :
    let q := p₁ * p₂
    have hq : 0 < q := Nat.mul_pos hp₁ hp₂
    have hab : (gaussianProdRe a₁ b₁ a₂ b₂) ^ 2 + (gaussianProdIm a₁ b₁ a₂ b₂) ^ 2 = (q : ℤ) := by
      rw [sq_add_sq_gaussianProd, h₁, h₂, Nat.cast_mul]
    (fun v ↦ Real.sqrt (q : ℝ) • gaussianConjRotIsometry hq hab v) ''
      (gaussianIdealLattice a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      (((p₂ : ℝ) • gaussianIdealLattice a₁ b₁ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  dsimp only
  have hleft := sqrt_smul_gaussianConjRotIsometry_image_left hp₂ hp₁ h₂ h₁
  have hab₁₂ : (gaussianProdRe a₁ b₁ a₂ b₂) ^ 2 + (gaussianProdIm a₁ b₁ a₂ b₂) ^ 2 =
      ((p₁ * p₂ : ℕ) : ℤ) := by rw [sq_add_sq_gaussianProd, h₁, h₂, Nat.cast_mul]
  have hab₂₁ : (gaussianProdRe a₂ b₂ a₁ b₁) ^ 2 + (gaussianProdIm a₂ b₂ a₁ b₁) ^ 2 =
      ((p₂ * p₁ : ℕ) : ℤ) := by rw [sq_add_sq_gaussianProd, h₂, h₁, Nat.cast_mul]
  have hfun : (fun v ↦ Real.sqrt ((p₁ * p₂ : ℕ) : ℝ) •
        gaussianConjRotIsometry (Nat.mul_pos hp₁ hp₂) hab₁₂ v) =
      (fun v ↦ Real.sqrt ((p₂ * p₁ : ℕ) : ℝ) •
        gaussianConjRotIsometry (Nat.mul_pos hp₂ hp₁) hab₂₁ v) := by
    funext v; refine euclideanSpace_fin2_ext ?_ ?_
    · rw [sqrt_smul_gaussianConjRotIsometry_apply_zero,
        sqrt_smul_gaussianConjRotIsometry_apply_zero, gaussianProdRe_comm, gaussianProdIm_comm]
    · rw [sqrt_smul_gaussianConjRotIsometry_apply_one,
        sqrt_smul_gaussianConjRotIsometry_apply_one, gaussianProdRe_comm, gaussianProdIm_comm]
  rw [hfun]; exact hleft
/-- The rotated-scaled similarity $S(v) = \sqrt{q} \cdot U(v)$ maps the Gaussian-integer lattice
tower $\Lambda' \subset \Lambda_1, \Lambda_2 \subset \mathbb{Z}^2$ onto the CRT lattice index code
tower $q\mathbb{Z}^2 \subset \Lambda_{\{1\}}, \Lambda_{\{0\}} \subset \Lambda'$, and witnesses
`ZLattice.AreSimilar Λ' ℤ²`. -/
theorem gaussianSimilarity_maps_tower {p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hne : p₁ ≠ p₂) {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = (p₁ : ℤ)) (h₂ : a₂ ^ 2 + b₂ ^ 2 = (p₂ : ℤ)) :
    let a := gaussianProdRe a₁ b₁ a₂ b₂
    let b := gaussianProdIm a₁ b₁ a₂ b₂
    let q := p₁ * p₂
    have hq : 0 < q := Nat.mul_pos hp₁.pos hp₂.pos
    have hab : a ^ 2 + b ^ 2 = (q : ℤ) := by
      rw [sq_add_sq_gaussianProd, h₁, h₂, Nat.cast_mul]
    let S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun v ↦ Real.sqrt (q : ℝ) • gaussianConjRotIsometry hq hab v
    let C : ∀ j : Fin 2, Submodule (ZMod (![p₁, p₂] j)) (Fin 2 → ZMod (![p₁, p₂] j)) :=
      fun j ↦ cyclicGeneratorCode (![p₁, p₂] j) (![![a₁, b₁], ![a₂, b₂]] j)
    S '' (stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) =
        (gaussianIdealLattice a b : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ZLattice.AreSimilar (gaussianIdealLattice a b) (stdEuclideanLattice 2) ∧
      S '' (gaussianIdealLattice a b : Set (EuclideanSpace ℝ (Fin 2))) =
        (((q : ℝ) • stdEuclideanLattice 2 : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) ∧
      S '' (gaussianIdealLattice a₁ b₁ : Set (EuclideanSpace ℝ (Fin 2))) =
        (crtSubcodeLattice ![p₁, p₂] C {0} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      S '' (gaussianIdealLattice a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
        (crtSubcodeLattice ![p₁, p₂] C {1} : Set (EuclideanSpace ℝ (Fin 2))) := by
  dsimp only
  set a := gaussianProdRe a₁ b₁ a₂ b₂; set b := gaussianProdIm a₁ b₁ a₂ b₂; set q := p₁ * p₂
  have hq : 0 < q := Nat.mul_pos hp₁.pos hp₂.pos
  have hab : a ^ 2 + b ^ 2 = (q : ℤ) := by
    rw [sq_add_sq_gaussianProd, h₁, h₂, Nat.cast_mul]
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have hcop₁ : IsCoprime a₁ b₁ := isCoprime_of_sq_add_sq_prime hp₁ h₁
  have hcop₂ : IsCoprime a₂ b₂ := isCoprime_of_sq_add_sq_prime hp₂ h₂
  refine ⟨sqrt_smul_gaussianConjRotIsometry_image_std hq hab,
    areSimilar_gaussianIdealLattice_stdEuclideanLattice hq hab,
    sqrt_smul_gaussianConjRotIsometry_image_ideal hq hab, ?_, ?_⟩
  · rw [sqrt_smul_gaussianConjRotIsometry_image_left hp₁.pos hp₂.pos h₁ h₂,
      crtSubcodeLattice_two_singleton_zero hcop]
    dsimp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
    rw [gaussianIdealLattice_eq_constructionALattice h₂ hcop₂]
  · rw [sqrt_smul_gaussianConjRotIsometry_image_right hp₁.pos hp₂.pos h₁ h₂,
      crtSubcodeLattice_two_singleton_one hcop]
    dsimp only [Matrix.cons_val_zero]
    rw [gaussianIdealLattice_eq_constructionALattice h₁ hcop₁]
/-- Induced additive isomorphism $\mathbb{Z}^2 / \Lambda_{a,b} \simeq_+ \Lambda_{a,b} /
q\mathbb{Z}^2$ from the rotated-scaled similarity $S(v) = \sqrt{q} \cdot U(v)$. -/
def gaussianQuotientSimilarityEquiv {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (q : ℤ)) :
    (stdEuclideanLattice 2 ⧸
      (gaussianIdealLattice a b).submoduleOf (stdEuclideanLattice 2)) ≃+
    (gaussianIdealLattice a b ⧸
      ((q : ℝ) • stdEuclideanLattice 2).submoduleOf (gaussianIdealLattice a b)) :=
  linearEquivQuotientEquiv
    (gaussianSimilarityLinearEquiv hq hab (Real.sqrt (q : ℝ))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne')
    (by rw [← sqrt_smul_gaussianConjRotIsometry_image_std hq hab]; rfl)
    (by rw [← sqrt_smul_gaussianConjRotIsometry_image_ideal hq hab]; rfl)
/-- Evaluation of `gaussianQuotientSimilarityEquiv` on cosets:
`⟦z⟧ ↦ ⟦√q • U(z)⟧`. -/
@[simp]
theorem gaussianQuotientSimilarityEquiv_mk {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (q : ℤ)) (z : stdEuclideanLattice 2)
    (hz : Real.sqrt (q : ℝ) • gaussianConjRotIsometry hq hab z.1 ∈ gaussianIdealLattice a b) :
    gaussianQuotientSimilarityEquiv hq hab (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨Real.sqrt (q : ℝ) • gaussianConjRotIsometry hq hab z.1, hz⟩ := by
  rfl
end GaussianSimilarity

/-! ### Section 4: Gaussian-Integer Lattice Index Coding Isomorphism and Cardinalities -/
section GaussianIndexCode
/-- Gaussian-integer lattice index coding isomorphism
$\varphi : (\Lambda_1 / \Lambda') \times (\Lambda_2 / \Lambda') \xrightarrow{\sim}
\mathbb{Z}^2 / \Lambda'$, mapping $(\llbracket w_1 \rrbracket, \llbracket w_2 \rrbracket) \mapsto
\llbracket w_1 + w_2 \rrbracket$. -/
def gaussianIndexQuotientEquiv {p₁ p₂ : ℕ} (hcop : Nat.Coprime p₁ p₂)
    {a₁ b₁ a₂ b₂ : ℤ} (h₁ : a₁ ^ 2 + b₁ ^ 2 = (p₁ : ℤ)) (h₂ : a₂ ^ 2 + b₂ ^ 2 = (p₂ : ℤ)) :
    ((gaussianIdealLattice a₁ b₁ ⧸
        (gaussianIdealLattice (gaussianProdRe a₁ b₁ a₂ b₂)
          (gaussianProdIm a₁ b₁ a₂ b₂)).submoduleOf (gaussianIdealLattice a₁ b₁)) ×
      (gaussianIdealLattice a₂ b₂ ⧸
        (gaussianIdealLattice (gaussianProdRe a₁ b₁ a₂ b₂)
          (gaussianProdIm a₁ b₁ a₂ b₂)).submoduleOf (gaussianIdealLattice a₂ b₂))) ≃+
    (stdEuclideanLattice 2 ⧸
      (gaussianIdealLattice (gaussianProdRe a₁ b₁ a₂ b₂)
        (gaussianProdIm a₁ b₁ a₂ b₂)).submoduleOf (stdEuclideanLattice 2)) :=
  let Λ' := gaussianIdealLattice (gaussianProdRe a₁ b₁ a₂ b₂) (gaussianProdIm a₁ b₁ a₂ b₂)
  let Λ₁ := gaussianIdealLattice a₁ b₁
  let Λ₂ := gaussianIdealLattice a₂ b₂
  let Z := stdEuclideanLattice 2
  let h₁Z : Λ₁ ≤ Z := gaussianIdealLattice_le_stdEuclideanLattice a₁ b₁
  let h₂Z : Λ₂ ≤ Z := gaussianIdealLattice_le_stdEuclideanLattice a₂ b₂
  let i₁ : Λ₁ →ₗ[ℤ] (Z ⧸ Λ'.submoduleOf Z) := (Submodule.mkQ _).comp (Submodule.inclusion h₁Z)
  let i₂ : Λ₂ →ₗ[ℤ] (Z ⧸ Λ'.submoduleOf Z) := (Submodule.mkQ _).comp (Submodule.inclusion h₂Z)
  let q₁ : (Λ₁ ⧸ Λ'.submoduleOf Λ₁) →+ (Z ⧸ Λ'.submoduleOf Z) :=
    (Submodule.liftQ _ i₁ fun _ hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr hx).toAddMonoidHom
  let q₂ : (Λ₂ ⧸ Λ'.submoduleOf Λ₂) →+ (Z ⧸ Λ'.submoduleOf Z) :=
    (Submodule.liftQ _ i₂ fun _ hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr hx).toAddMonoidHom
  let φ : ((Λ₁ ⧸ Λ'.submoduleOf Λ₁) × (Λ₂ ⧸ Λ'.submoduleOf Λ₂)) →+ (Z ⧸ Λ'.submoduleOf Z) :=
    { toFun := fun p ↦ q₁ p.1 + q₂ p.2
      map_zero' := by dsimp; rw [map_zero, map_zero, add_zero]
      map_add' := fun x y ↦ by dsimp; rw [map_add, map_add, add_add_add_comm] }
  AddEquiv.ofBijective φ
    ⟨by
      rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hxy
      refine Quotient.inductionOn₂' x₁ y₁ (fun u₁ v₁ ↦ ?_) hxy
      refine Quotient.inductionOn₂' x₂ y₂ (fun u₂ v₂ h ↦ ?_)
      change Submodule.Quotient.mk (p := Λ'.submoduleOf Z) (⟨u₁.1, h₁Z u₁.2⟩ : Z) +
          Submodule.Quotient.mk (p := Λ'.submoduleOf Z) (⟨u₂.1, h₂Z u₂.2⟩ : Z) =
        Submodule.Quotient.mk (p := Λ'.submoduleOf Z) (⟨v₁.1, h₁Z v₁.2⟩ : Z) +
          Submodule.Quotient.mk (p := Λ'.submoduleOf Z) (⟨v₂.1, h₂Z v₂.2⟩ : Z) at h
      rw [← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq] at h
      have hsum : (u₁.1 - v₁.1) + (u₂.1 - v₂.1) ∈ Λ' := by
        have heq : (u₁.1 - v₁.1) + (u₂.1 - v₂.1) = (u₁.1 + u₂.1) - (v₁.1 + v₂.1) := by abel
        rw [heq]; exact h
      have hd₁ : u₁.1 - v₁.1 ∈ Λ₁ := Λ₁.sub_mem u₁.2 v₁.2
      have hd₂ : u₂.1 - v₂.1 ∈ Λ₂ := Λ₂.sub_mem u₂.2 v₂.2
      have hd₁_in_Λ₂ : u₁.1 - v₁.1 ∈ Λ₂ := by
        have h' := Λ₂.sub_mem (gaussianIdealLattice_prod_le_right a₁ b₁ a₂ b₂ hsum) hd₂
        simpa [add_sub_cancel_right] using h'
      have hd₂_in_Λ₁ : u₂.1 - v₂.1 ∈ Λ₁ := by
        have h' := Λ₁.sub_mem (gaussianIdealLattice_prod_le_left a₁ b₁ a₂ b₂ hsum) hd₁
        simpa [add_sub_cancel_left] using h'
      have hinf := gaussianIdealLattice_inf_eq_prod hcop h₁ h₂
      have h1' : u₁ - v₁ ∈ Λ'.submoduleOf Λ₁ := by
        change u₁.1 - v₁.1 ∈ Λ'; dsimp only [Λ']; rw [← hinf]; exact ⟨hd₁, hd₁_in_Λ₂⟩
      have h2' : u₂ - v₂ ∈ Λ'.submoduleOf Λ₂ := by
        change u₂.1 - v₂.1 ∈ Λ'; dsimp only [Λ']; rw [← hinf]; exact ⟨hd₂_in_Λ₁, hd₂⟩
      exact Prod.ext ((Submodule.Quotient.eq (Λ'.submoduleOf Λ₁)).mpr h1')
        ((Submodule.Quotient.eq (Λ'.submoduleOf Λ₂)).mpr h2'),
    by
      intro r; refine Quotient.inductionOn' r fun z ↦ ?_
      have hsup : z.1 ∈ Λ₁ ⊔ Λ₂ := by
        rw [gaussianIdealLattice_sup_eq_stdEuclideanLattice hcop h₁ h₂]; exact z.2
      obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp hsup
      refine ⟨(Submodule.Quotient.mk ⟨w₁, hw₁⟩, Submodule.Quotient.mk ⟨w₂, hw₂⟩), ?_⟩
      change Submodule.Quotient.mk (p := Λ'.submoduleOf Z) (⟨w₁, h₁Z hw₁⟩ : Z) +
          Submodule.Quotient.mk (p := Λ'.submoduleOf Z) (⟨w₂, h₂Z hw₂⟩ : Z) =
        Submodule.Quotient.mk (p := Λ'.submoduleOf Z) z
      rw [← Submodule.Quotient.mk_add]; congr 1; exact Subtype.ext hsum⟩
/-- Evaluation of `gaussianIndexQuotientEquiv` on cosets:
$\varphi(\llbracket w_1 \rrbracket, \llbracket w_2 \rrbracket) =
\llbracket w_1 + w_2 \rrbracket$. -/
@[simp]
theorem gaussianIndexQuotientEquiv_mk {p₁ p₂ : ℕ} (hcop : Nat.Coprime p₁ p₂)
    {a₁ b₁ a₂ b₂ : ℤ} (h₁ : a₁ ^ 2 + b₁ ^ 2 = (p₁ : ℤ)) (h₂ : a₂ ^ 2 + b₂ ^ 2 = (p₂ : ℤ))
    (w₁ : gaussianIdealLattice a₁ b₁) (w₂ : gaussianIdealLattice a₂ b₂) :
    gaussianIndexQuotientEquiv hcop h₁ h₂
        (Submodule.Quotient.mk w₁, Submodule.Quotient.mk w₂) =
      Submodule.Quotient.mk
        ⟨w₁.1 + w₂.1, (stdEuclideanLattice 2).add_mem
          (gaussianIdealLattice_le_stdEuclideanLattice a₁ b₁ w₁.2)
          (gaussianIdealLattice_le_stdEuclideanLattice a₂ b₂ w₂.2)⟩ := by
  change Submodule.Quotient.mk (p := (gaussianIdealLattice (gaussianProdRe a₁ b₁ a₂ b₂)
      (gaussianProdIm a₁ b₁ a₂ b₂)).submoduleOf (stdEuclideanLattice 2))
      ⟨w₁.1, gaussianIdealLattice_le_stdEuclideanLattice a₁ b₁ w₁.2⟩ +
    Submodule.Quotient.mk (p := (gaussianIdealLattice (gaussianProdRe a₁ b₁ a₂ b₂)
      (gaussianProdIm a₁ b₁ a₂ b₂)).submoduleOf (stdEuclideanLattice 2))
      ⟨w₂.1, gaussianIdealLattice_le_stdEuclideanLattice a₂ b₂ w₂.2⟩ = _
  rw [← Submodule.Quotient.mk_add]; rfl
/-- When $\gcd(a, b) = 1$, the cyclic code $\langle (a, b) \bmod q \rangle \le \mathbb{Z}_q^2$
has cardinality $q$. -/
theorem card_cyclicGeneratorCode_two_of_isCoprime {q : ℕ} [NeZero q] {a b : ℤ}
    (hcop : IsCoprime a b) : Nat.card (cyclicGeneratorCode q ![a, b]) = q := by
  obtain ⟨s, t, hst⟩ := hcop
  have hstq : (s : ZMod q) * (a : ZMod q) + (t : ZMod q) * (b : ZMod q) = 1 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod q) hst
    push_cast at hcast; exact hcast
  let e : ZMod q ≃ cyclicGeneratorCode q ![a, b] :=
    Equiv.ofBijective
      (fun u ↦ ⟨u • (fun i : Fin 2 ↦ (![a, b] i : ZMod q)),
        mem_cyclicGeneratorCode_iff.mpr ⟨u, rfl⟩⟩)
      ⟨by
        intro u₁ u₂ hu
        have h0 : u₁ * (a : ZMod q) = u₂ * (a : ZMod q) :=
          congrFun (congrArg Subtype.val hu) 0
        have h1 : u₁ * (b : ZMod q) = u₂ * (b : ZMod q) :=
          congrFun (congrArg Subtype.val hu) 1
        calc u₁ = u₁ * ((s : ZMod q) * (a : ZMod q) + (t : ZMod q) * (b : ZMod q)) := by
              rw [hstq, mul_one]
          _ = (s : ZMod q) * (u₁ * (a : ZMod q)) + (t : ZMod q) * (u₁ * (b : ZMod q)) := by ring
          _ = (s : ZMod q) * (u₂ * (a : ZMod q)) + (t : ZMod q) * (u₂ * (b : ZMod q)) := by
              rw [h0, h1]
          _ = u₂ * ((s : ZMod q) * (a : ZMod q) + (t : ZMod q) * (b : ZMod q)) := by ring
          _ = u₂ := by rw [hstq, mul_one],
      by
        rintro ⟨c, hc⟩; obtain ⟨u, rfl⟩ := mem_cyclicGeneratorCode_iff.mp hc; exact ⟨u, rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
/-- When $a^2 + b^2 = q > 0$ and $\gcd(a, b) = 1$,
$|\mathbb{Z}^2 / \Lambda_{a,b}| = |\Lambda_{a,b} / q\mathbb{Z}^2| = q$. -/
theorem card_quotient_stdEuclideanLattice_gaussianIdealLattice {q : ℕ} (hq : 0 < q) {a b : ℤ}
    (hab : a ^ 2 + b ^ 2 = (q : ℤ)) (hcop : IsCoprime a b) :
    Nat.card (stdEuclideanLattice 2 ⧸
        (gaussianIdealLattice a b).submoduleOf (stdEuclideanLattice 2)) = q := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [Nat.card_congr (gaussianQuotientSimilarityEquiv hq hab).toEquiv,
    gaussianIdealLattice_eq_constructionALattice hab hcop,
    card_quotient_constructionALattice, card_cyclicGeneratorCode_two_of_isCoprime hcop]
private def gaussianLeftQuotientEquiv {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {a₁ b₁ a₂ b₂ : ℤ} (h₁ : a₁ ^ 2 + b₁ ^ 2 = (p₁ : ℤ)) (h₂ : a₂ ^ 2 + b₂ ^ 2 = (p₂ : ℤ)) :
    (gaussianIdealLattice a₁ b₁ ⧸
      (gaussianIdealLattice (gaussianProdRe a₁ b₁ a₂ b₂)
        (gaussianProdIm a₁ b₁ a₂ b₂)).submoduleOf (gaussianIdealLattice a₁ b₁)) ≃+
    (gaussianIdealLattice a₂ b₂ ⧸
      ((p₂ : ℝ) • stdEuclideanLattice 2).submoduleOf (gaussianIdealLattice a₂ b₂)) :=
  let q := p₁ * p₂
  have hq : 0 < q := Nat.mul_pos hp₁ hp₂
  have hab : (gaussianProdRe a₁ b₁ a₂ b₂) ^ 2 + (gaussianProdIm a₁ b₁ a₂ b₂) ^ 2 = (q : ℤ) := by
    rw [sq_add_sq_gaussianProd, h₁, h₂, Nat.cast_mul]
  have hp₁_ne : (p₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp₁.ne'
  have hc_ne : (p₁ : ℝ)⁻¹ * Real.sqrt (q : ℝ) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hp₁_ne) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne'
  linearEquivQuotientEquiv (gaussianSimilarityLinearEquiv hq hab _ hc_ne)
    (by
      have himg := sqrt_smul_gaussianConjRotIsometry_image_left hp₁ hp₂ h₁ h₂
      ext w; constructor
      · rintro ⟨x, hx, rfl⟩
        have hmem : Real.sqrt (q : ℝ) • gaussianConjRotIsometry hq hab x ∈
            ((p₁ : ℝ) • gaussianIdealLattice a₂ b₂ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) := by
          change _ ∈ (((p₁ : ℝ) • gaussianIdealLattice a₂ b₂ :
            Submodule ℤ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))
          rw [← himg]; exact ⟨x, hx, rfl⟩
        rw [Submodule.mem_smul_pointwise_iff_exists] at hmem; obtain ⟨y, hy, hyEq⟩ := hmem
        change (((p₁ : ℝ)⁻¹ * Real.sqrt (q : ℝ)) • gaussianConjRotIsometry hq hab x) ∈
          gaussianIdealLattice a₂ b₂
        rw [mul_smul, ← hyEq, inv_smul_smul₀ hp₁_ne]; exact hy
      · intro hw
        have hmem : (p₁ : ℝ) • w ∈
            (fun v ↦ Real.sqrt (q : ℝ) • gaussianConjRotIsometry hq hab v) ''
              (gaussianIdealLattice a₁ b₁ : Set (EuclideanSpace ℝ (Fin 2))) := by
          rw [himg]; exact Submodule.smul_mem_pointwise_smul w _ _ hw
        obtain ⟨x, hx, hxEq⟩ := hmem; dsimp only at hxEq
        refine ⟨x, hx, ?_⟩
        rw [gaussianSimilarityLinearEquiv_apply, mul_smul, hxEq, inv_smul_smul₀ hp₁_ne])
    (by
      have himg := sqrt_smul_gaussianConjRotIsometry_image_ideal hq hab
      ext w; constructor
      · rintro ⟨x, hx, rfl⟩
        have hmem : Real.sqrt (q : ℝ) • gaussianConjRotIsometry hq hab x ∈
            ((q : ℝ) • stdEuclideanLattice 2 :
              Submodule ℤ (EuclideanSpace ℝ (Fin 2))) := by
          change _ ∈ (((q : ℝ) • stdEuclideanLattice 2 :
            Submodule ℤ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))
          rw [← himg]; exact ⟨x, hx, rfl⟩
        rw [Submodule.mem_smul_pointwise_iff_exists] at hmem; obtain ⟨z, hz, hzEq⟩ := hmem
        change (((p₁ : ℝ)⁻¹ * Real.sqrt (q : ℝ)) • gaussianConjRotIsometry hq hab x) ∈
          ((p₂ : ℝ) • stdEuclideanLattice 2 : Submodule ℤ (EuclideanSpace ℝ (Fin 2)))
        rw [mul_smul, ← hzEq, smul_smul]
        rw [Submodule.mem_smul_pointwise_iff_exists]
        refine ⟨z, hz, ?_⟩
        congr 1; simp [q, Nat.cast_mul, inv_mul_cancel_left₀ hp₁_ne]
      · intro hw
        rw [SetLike.mem_coe, Submodule.mem_smul_pointwise_iff_exists] at hw
        obtain ⟨z, hz, rfl⟩ := hw
        have hmem : (p₁ : ℝ) • ((p₂ : ℝ) • z) ∈
            (fun v ↦ Real.sqrt (q : ℝ) • gaussianConjRotIsometry hq hab v) ''
              (gaussianIdealLattice (gaussianProdRe a₁ b₁ a₂ b₂)
                (gaussianProdIm a₁ b₁ a₂ b₂) : Set (EuclideanSpace ℝ (Fin 2))) := by
          rw [himg]; rw [SetLike.mem_coe, Submodule.mem_smul_pointwise_iff_exists]
          refine ⟨z, hz, ?_⟩
          rw [smul_smul]; congr 1; simp [q, Nat.cast_mul]
        obtain ⟨x, hx, hxEq⟩ := hmem; dsimp only at hxEq
        refine ⟨x, hx, ?_⟩
        rw [gaussianSimilarityLinearEquiv_apply, mul_smul, hxEq, inv_smul_smul₀ hp₁_ne])
/-- For primes $p_1 = a_1^2 + b_1^2$ and $p_2 = a_2^2 + b_2^2$, $|\Lambda_1 / \Lambda'| = p_2$. -/
theorem card_quotient_gaussianIdealLattice_left {p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁)
    (hp₂ : Nat.Prime p₂) {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = (p₁ : ℤ)) (h₂ : a₂ ^ 2 + b₂ ^ 2 = (p₂ : ℤ)) :
    Nat.card (gaussianIdealLattice a₁ b₁ ⧸
      (gaussianIdealLattice (gaussianProdRe a₁ b₁ a₂ b₂)
        (gaussianProdIm a₁ b₁ a₂ b₂)).submoduleOf (gaussianIdealLattice a₁ b₁)) = p₂ := by
  have : NeZero p₂ := ⟨hp₂.ne_zero⟩
  have hcop₂ := isCoprime_of_sq_add_sq_prime hp₂ h₂
  rw [Nat.card_congr (gaussianLeftQuotientEquiv hp₁.pos hp₂.pos h₁ h₂).toEquiv,
    gaussianIdealLattice_eq_constructionALattice h₂ hcop₂,
    card_quotient_constructionALattice, card_cyclicGeneratorCode_two_of_isCoprime hcop₂]
/-- For primes $p_1 = a_1^2 + b_1^2$ and $p_2 = a_2^2 + b_2^2$, $|\Lambda_2 / \Lambda'| = p_1$. -/
theorem card_quotient_gaussianIdealLattice_right {p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁)
    (hp₂ : Nat.Prime p₂) {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : a₁ ^ 2 + b₁ ^ 2 = (p₁ : ℤ)) (h₂ : a₂ ^ 2 + b₂ ^ 2 = (p₂ : ℤ)) :
    Nat.card (gaussianIdealLattice a₂ b₂ ⧸
      (gaussianIdealLattice (gaussianProdRe a₁ b₁ a₂ b₂)
        (gaussianProdIm a₁ b₁ a₂ b₂)).submoduleOf (gaussianIdealLattice a₂ b₂)) = p₁ := by
  rw [gaussianProdRe_comm, gaussianProdIm_comm]
  exact card_quotient_gaussianIdealLattice_left hp₂ hp₁ h₂ h₁
/-- Complete instantiation of the Gaussian-integer lattice index code and rotated-scaled CRT
similarity for $p_1 = 2 = 1^2 + 1^2$, $p_2 = 5 = 1^2 + 2^2$, $(a, b) = (-1, 3)$, $q = 10$:
ideal-lattice CRT identification, similarity to $\mathbb{Z}^2$, tower mapping of $\mathbb{Z}^2$,
$\Lambda'$, $\Lambda_1$, $\Lambda_2$ onto $\Lambda'$, $10\mathbb{Z}^2$, $\Lambda_{\{1\}}$,
$\Lambda_{\{0\}}$, quotient cardinalities $5, 2, 10, 10$, and uniform side-information gain
$20 \log_{10} 2$. -/
theorem example3_gaussian_index_code :
    let p : Fin 2 → ℕ := ![2, 5]
    let C : ∀ j : Fin 2, Submodule (ZMod (p j)) (Fin 2 → ZMod (p j)) :=
      fun j ↦ cyclicGeneratorCode (p j) (![![1, 1], ![1, 2]] j)
    let Λ₁ := gaussianIdealLattice 1 1
    let Λ₂ := gaussianIdealLattice 1 2
    let Λ' := gaussianIdealLattice (-1) 3
    let S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun v ↦ Real.sqrt (10 : ℝ) •
        gaussianConjRotIsometry (q := 10) (by decide) (a := -1) (b := 3) (by decide) v
    IsCoprime (-1 : ℤ) (3 : ℤ) ∧
      Λ' = constructionPiALattice p C ∧
      ZLattice.AreSimilar Λ' (stdEuclideanLattice 2) ∧
      S '' (stdEuclideanLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) =
        (Λ' : Set (EuclideanSpace ℝ (Fin 2))) ∧
      S '' (Λ' : Set (EuclideanSpace ℝ (Fin 2))) =
        (((10 : ℝ) • stdEuclideanLattice 2 : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) ∧
      S '' (Λ₁ : Set (EuclideanSpace ℝ (Fin 2))) =
        (crtSubcodeLattice p C {0} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      S '' (Λ₂ : Set (EuclideanSpace ℝ (Fin 2))) =
        (crtSubcodeLattice p C {1} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Nat.card (Λ₁ ⧸ Λ'.submoduleOf Λ₁) = 5 ∧
      Nat.card (Λ₂ ⧸ Λ'.submoduleOf Λ₂) = 2 ∧
      Nat.card (stdEuclideanLattice 2 ⧸
        Λ'.submoduleOf (stdEuclideanLattice 2)) = 10 ∧
      Nat.card (Λ' ⧸ ((10 : ℝ) • stdEuclideanLattice 2).submoduleOf Λ') = 10 ∧
      crtSideInfoGain p C {0} = 20 * Real.logb 10 2 ∧
      crtSideInfoGain p C {1} = 20 * Real.logb 10 2 := by
  dsimp only
  have hp₁ : Nat.Prime 2 := by decide
  have hp₂ : Nat.Prime 5 := by decide
  have hne : (2 : ℕ) ≠ 5 := by decide
  have h₁ : (1 : ℤ) ^ 2 + (1 : ℤ) ^ 2 = (2 : ℕ) := by decide
  have h₂ : (1 : ℤ) ^ 2 + (2 : ℤ) ^ 2 = (5 : ℕ) := by decide
  have ha : gaussianProdRe 1 1 1 2 = -1 := by decide
  have hb : gaussianProdIm 1 1 1 2 = 3 := by decide
  have hcop : IsCoprime (-1 : ℤ) (3 : ℤ) := ha ▸ hb ▸ isCoprime_gaussianProd hp₁ hp₂ hne h₁ h₂
  have htower := gaussianSimilarity_maps_tower hp₁ hp₂ hne h₁ h₂
  have hprod10 : prodMod ![2, 5] = 10 := by rw [prodMod_def]; decide
  have hcrt := (crtCode_gaussianProd hp₁ hp₂ hne h₁ h₂).2.2
  have hΛ'_piA : gaussianIdealLattice (-1) 3 =
      constructionPiALattice ![2, 5]
        (fun j : Fin 2 ↦ cyclicGeneratorCode (![2, 5] j) (![![1, 1], ![1, 2]] j)) := by
    rw [constructionPiALattice_def, hcrt, ha, hb,
      gaussianIdealLattice_eq_constructionALattice (q := 10) (by decide) hcop]
    ext w; simp only [mem_constructionALattice_iff, mem_cyclicGeneratorCode_intCast_iff, hprod10]
  have hcard1 : Nat.card (gaussianIdealLattice 1 1 ⧸
      (gaussianIdealLattice (-1) 3).submoduleOf (gaussianIdealLattice 1 1)) = 5 := by
    simpa [ha, hb] using card_quotient_gaussianIdealLattice_left hp₁ hp₂ h₁ h₂
  have hcard2 : Nat.card (gaussianIdealLattice 1 2 ⧸
      (gaussianIdealLattice (-1) 3).submoduleOf (gaussianIdealLattice 1 2)) = 2 := by
    simpa [ha, hb] using card_quotient_gaussianIdealLattice_right hp₁ hp₂ h₁ h₂
  have hcardZ : Nat.card (stdEuclideanLattice 2 ⧸
      (gaussianIdealLattice (-1) 3).submoduleOf (stdEuclideanLattice 2)) = 10 :=
    card_quotient_stdEuclideanLattice_gaussianIdealLattice (q := 10) (by decide) (by decide) hcop
  have hcardQ : Nat.card (gaussianIdealLattice (-1) 3 ⧸
      ((10 : ℝ) • stdEuclideanLattice 2).submoduleOf (gaussianIdealLattice (-1) 3)) =
      10 := by
    have hEq := Nat.card_congr
      (gaussianQuotientSimilarityEquiv (q := 10) (by decide) (a := -1) (b := 3)
        (by decide)).toEquiv
    rw [hcardZ] at hEq
    simpa only [Nat.cast_ofNat] using hEq.symm
  have hfin1 : ∀ i : Fin 2, finProdFinEquiv ((0 : Fin 1), i) = i := fun i ↦ by
    fin_cases i <;> decide
  have hC_cart : (fun j : Fin 2 ↦ cyclicGeneratorCode (![2, 5] j) (![![1, 1], ![1, 2]] j)) =
      (fun j : Fin 2 ↦ cartesianCyclicCode (![2, 5] j) 1 ![-1, 3]) := by
    have hcrt_all := crtCode_gaussianProd hp₁ hp₂ hne h₁ h₂
    have h1eq : cyclicGeneratorCode 2 ![-1, 3] = cyclicGeneratorCode 2 ![1, 1] := by
      simpa [ha, hb] using hcrt_all.1
    have h2eq : cyclicGeneratorCode 5 ![-1, 3] = cyclicGeneratorCode 5 ![1, 2] := by
      simpa [ha, hb] using hcrt_all.2.1
    funext j; fin_cases j
    · change cyclicGeneratorCode 2 ![1, 1] = cartesianCyclicCode 2 1 ![-1, 3]
      rw [← h1eq]; ext c; rw [mem_cartesianCyclicCode_iff_forall_block]; constructor
      · intro hc b; fin_cases b; simpa [hfin1] using hc
      · intro h; simpa [hfin1] using h 0
    · change cyclicGeneratorCode 5 ![1, 2] = cartesianCyclicCode 5 1 ![-1, 3]
      rw [← h2eq]; ext c; rw [mem_cartesianCyclicCode_iff_forall_block]; constructor
      · intro hc b; fin_cases b; simpa [hfin1] using hc
      · intro h; simpa [hfin1] using h 0
  have hsys : HasSubsetSumSquaresCongruence (![2, 5] : Fin 2 → ℕ) (![-1, 3] : Fin 2 → ℤ) := by
    rw [hasSubsetSumSquaresCongruence_iff]
    have hfin : ∀ K : Finset (Fin 2), K.Nonempty →
        ∃ b ∈ ({![1, 1], ![1, 2], ![-1, 3]} : Finset (Fin 2 → ℤ)),
        ∃ lam ∈ ({1, 4} : Finset ℤ),
          (∑ i : Fin 2, (b i) ^ 2 = ((∏ j ∈ K, (![2, 5] : Fin 2 → ℕ) j : ℕ) : ℤ)) ∧
            ∀ i : Fin 2, ((lam : ZMod (∏ j ∈ K, (![2, 5] : Fin 2 → ℕ) j)) *
              (b i : ZMod (∏ j ∈ K, (![2, 5] : Fin 2 → ℕ) j))) =
                ((![-1, 3] : Fin 2 → ℤ) i :
                  ZMod (∏ j ∈ K, (![2, 5] : Fin 2 → ℕ) j)) := by decide
    intro K hK; obtain ⟨b, _, lam, _, hs, hc⟩ := hfin K hK; exact ⟨b, lam, hs, hc⟩
  have hgain0 : crtSideInfoGain ![2, 5]
      (fun j : Fin 2 ↦ cyclicGeneratorCode (![2, 5] j) (![![1, 1], ![1, 2]] j)) {0} =
      20 * Real.logb 10 2 := by
    rw [hC_cart]
    have hg := crtSideInfoGain_cartesianCyclicCode (r := 2) (m := 1) (N := 2) Nat.one_pos
      (p := ![2, 5]) (by decide) (by decide) (x := ![-1, 3])
      (by rw [prodMod_def]; decide) hsys (S := {0}) (by decide) (by decide)
    linarith
  have hgain1 : crtSideInfoGain ![2, 5]
      (fun j : Fin 2 ↦ cyclicGeneratorCode (![2, 5] j) (![![1, 1], ![1, 2]] j)) {1} =
      20 * Real.logb 10 2 := by
    rw [hC_cart]
    have hg := crtSideInfoGain_cartesianCyclicCode (r := 2) (m := 1) (N := 2) Nat.one_pos
      (p := ![2, 5]) (by decide) (by decide) (x := ![-1, 3])
      (by rw [prodMod_def]; decide) hsys (S := {1}) (by decide) (by decide)
    linarith
  refine ⟨hcop, hΛ'_piA, ?_, ?_, ?_, ?_, ?_, hcard1, hcard2, hcardZ, hcardQ, hgain0, hgain1⟩
  · simpa [ha, hb] using htower.2.1
  · simpa [ha, hb] using htower.1
  · simpa [ha, hb] using htower.2.2.1
  · simpa [ha, hb] using htower.2.2.2.1
  · simpa [ha, hb] using htower.2.2.2.2
/-- Non-degenerate joint-hypothesis witness for the center-density and equal-rank overall
side-information gain bounds on $r = 2$, $n = 2$, $k = 1$, $p = (2, 5)$,
$\mathcal{C}_0 = \langle (1, 1) \bmod 2 \rangle$, $\mathcal{C}_1 = \langle (1, 2) \bmod 5
\rangle$, and all nontrivial side-information sets $S \subset \{0, 1\}$. -/
theorem nonvacuity_crtOverallSideInfoGain_centerDensity :
    let p : Fin 2 → ℕ := ![2, 5]
    let C : ∀ j : Fin 2, Submodule (ZMod (p j)) (Fin 2 → ZMod (p j)) :=
      fun j ↦ cyclicGeneratorCode (p j) (![![1, 1], ![1, 2]] j)
    let receivers : Set (Finset (Fin 2)) := {S : Finset (Fin 2) | S.Nonempty ∧ Sᶜ.Nonempty}
    (∀ j : Fin 2, Nat.Prime (p j)) ∧
      Pairwise (Nat.Coprime on p) ∧
      ({0} : Finset (Fin 2)) ∈ receivers ∧
      ({1} : Finset (Fin 2)) ∈ receivers ∧
      (∀ j : Fin 2, Module.finrank (ZMod (p j)) (C j) = 1) ∧
      (∀ S ∈ receivers,
        centerDensity (crtSubcodeLattice p C S) =
          centerDensity (constructionPiALattice p C) ∧
        0 < crtSideInfoRate p C S) ∧
      crtOverallSideInfoGain p C receivers ≤ 20 * Real.logb 10 2 ∧
      crtOverallSideInfoGain p C receivers ≤ (2 : ℝ) / (1 : ℝ) * (20 * Real.logb 10 2) := by
  dsimp only
  set p : Fin 2 → ℕ := ![2, 5]
  set C : ∀ j : Fin 2, Submodule (ZMod (p j)) (Fin 2 → ZMod (p j)) :=
    fun j ↦ cyclicGeneratorCode (p j) (![![1, 1], ![1, 2]] j)
  set receivers : Set (Finset (Fin 2)) := {S : Finset (Fin 2) | S.Nonempty ∧ Sᶜ.Nonempty}
  have hp : ∀ j : Fin 2, Nat.Prime (p j) := fun j ↦ by fin_cases j <;> decide
  have : ∀ j : Fin 2, NeZero (p j) := fun j ↦ ⟨(hp j).ne_zero⟩
  have hcop : Pairwise (Nat.Coprime on p) := pairwise_coprime_of_prime_injective hp
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [p]
  have h0mem : ({0} : Finset (Fin 2)) ∈ receivers := ⟨by decide, by decide⟩
  have h1mem : ({1} : Finset (Fin 2)) ∈ receivers := ⟨by decide, by decide⟩
  have hrank : ∀ j : Fin 2, Module.finrank (ZMod (p j)) (C j) = 1 := fun j ↦ by
    fin_cases j
    · have : Fact (Nat.Prime 2) := ⟨by decide⟩
      change Module.finrank (ZMod 2) (cyclicGeneratorCode 2 ![1, 1]) = 1
      rw [cyclicGeneratorCode_def]
      exact finrank_span_singleton fun h ↦ by simpa using congrFun h 0
    · have : Fact (Nat.Prime 5) := ⟨by decide⟩
      change Module.finrank (ZMod 5) (cyclicGeneratorCode 5 ![1, 2]) = 1
      rw [cyclicGeneratorCode_def]
      exact finrank_span_singleton fun h ↦ by simpa using congrFun h 0
  have hex := example3_gaussian_index_code
  have htower := gaussianSimilarity_maps_tower (p₁ := 2) (p₂ := 5) (by decide) (by decide)
    (by decide) (a₁ := 1) (b₁ := 1) (a₂ := 1) (b₂ := 2) (by decide) (by decide)
  have hsim_piA : ZLattice.AreSimilar (constructionPiALattice p C)
      (stdEuclideanLattice 2) := hex.2.1 ▸ hex.2.2.1
  let U := gaussianConjRotIsometry (q := 2 * 5) (by decide)
    (a := gaussianProdRe 1 1 1 2) (b := gaussianProdIm 1 1 1 2) (by decide)
  have hsim_of_img : ∀ {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))},
      (fun v ↦ Real.sqrt ((2 * 5 : ℕ) : ℝ) • U v) '' (L₂ : Set (EuclideanSpace ℝ (Fin 2))) =
        (L₁ : Set (EuclideanSpace ℝ (Fin 2))) → ZLattice.AreSimilar L₁ L₂ := fun himg ↦
    ZLattice.areSimilar_iff.mpr ⟨Real.sqrt ((2 * 5 : ℕ) : ℝ), Real.sqrt_pos.mpr (by norm_num),
      U, by rw [← himg]; ext w; simp [Set.mem_smul_set]⟩
  have hcd_eq : ∀ {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} [DiscreteTopology L]
      [IsZLattice ℝ L], ZLattice.AreSimilar L (constructionPiALattice p C) →
      centerDensity L = centerDensity (constructionPiALattice p C) := fun hsim ↦ by
    rw [centerDensity_def, centerDensity_def, ← ZLattice.centerDensity_def,
      ← ZLattice.centerDensity_def]
    exact hsim.centerDensity_eq (by decide)
  have hcd0 : centerDensity (crtSubcodeLattice p C {0}) =
      centerDensity (constructionPiALattice p C) :=
    hcd_eq ((hsim_of_img htower.2.2.2.1).trans
      ((areSimilar_gaussianIdealLattice_stdEuclideanLattice (q := 2) (by decide)
        (by decide)).trans hsim_piA.symm))
  have hcd1 : centerDensity (crtSubcodeLattice p C {1}) =
      centerDensity (constructionPiALattice p C) :=
    hcd_eq ((hsim_of_img htower.2.2.2.2).trans
      ((areSimilar_gaussianIdealLattice_stdEuclideanLattice (q := 5) (by decide)
        (by decide)).trans hsim_piA.symm))
  have hrate0 : 0 < crtSideInfoRate p C {0} := by
    rw [crtSideInfoRate_def, sideInfoRate_def, Finset.sum_singleton, messageRate_def,
      show Nat.card (C 0) = 2 from card_cyclicGeneratorCode_two_of_isCoprime (q := 2)
        ⟨1, 0, by ring⟩]
    exact mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by norm_num))
  have hrate1 : 0 < crtSideInfoRate p C {1} := by
    rw [crtSideInfoRate_def, sideInfoRate_def, Finset.sum_singleton, messageRate_def,
      show Nat.card (C 1) = 5 from card_cyclicGeneratorCode_two_of_isCoprime (q := 5)
        ⟨1, 0, by ring⟩]
    exact mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by norm_num))
  have hS_cases : ∀ S : Finset (Fin 2), S.Nonempty ∧ Sᶜ.Nonempty → S = {0} ∨ S = {1} := by decide
  refine ⟨hp, hcop, h0mem, h1mem, hrank, fun S hS ↦ ?_,
    crtOverallSideInfoGain_le_of_centerDensity_le hcop C h0mem (by decide) hcd0.le hrate0, ?_⟩
  · rcases hS_cases S hS with rfl | rfl
    · exact ⟨hcd0, hrate0⟩
    · exact ⟨hcd1, hrate1⟩
  · simpa using crtOverallSideInfoGain_le_same_rank hp C h0mem (by decide) (by decide) Nat.one_pos
      (fun j _ ↦ hrank j)
end GaussianIndexCode
end Papers.arxiv_2501_14921

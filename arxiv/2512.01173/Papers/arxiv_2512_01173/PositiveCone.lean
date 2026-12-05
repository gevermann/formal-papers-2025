module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiho Oi, Kaito Sato, "Spectrally additive
   maps on the positive cones of the Wiener algebra", arXiv:2512.01173,
   https://arxiv.org/abs/2512.01173, DOI: https://doi.org/10.1007/s00013-026-02224-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2512_01173.WienerAlgebra
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The Positive Cone of the Wiener Algebra, Bochner's Characterization, and Monomial Rigidity

This module formalizes the pointed positive cone $A(\mathbb{T})_+$ of the Wiener algebra on
`Circle`, proves Bochner's theorem identifying $A(\mathbb{T})_+$ with the positive-semidefinite
group kernels in $A(\mathbb{T})$, proves multiplicativity at unit-modulus points of normalized
positive-definite functions on `Circle`, and proves the scaled-circle monomial characterization
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_01173.wienerPositiveCone`,
  `Papers.arxiv_2512_01173.mem_wienerPositiveCone_iff`,
  `Papers.arxiv_2512_01173.mem_wienerPositiveCone_iff_re_im`,
  `Papers.arxiv_2512_01173.lpOnePositiveCone`,
  `Papers.arxiv_2512_01173.mem_lpOnePositiveCone_iff`: the pointed positive cones
  $A(\mathbb{T})_+$ and $\ell_1(\mathbb{Z})_+$.
- `Papers.arxiv_2512_01173.mem_wienerPositiveCone_iff_posSemidef`,
  `Papers.arxiv_2512_01173.mem_wienerPositiveCone_iff_isPositiveDefiniteSub`: Bochner's
  characterization $f \in A(\mathbb{T})_+ \iff (z, w) \mapsto f(z w^{-1})$ is positive
  semidefinite on `Circle`.
- `Papers.arxiv_2512_01173.wienerCircleInvEquiv_eq_star_of_mem_wienerPositiveCone`,
  `Papers.arxiv_2512_01173.star_mem_wienerPositiveCone`,
  `Papers.arxiv_2512_01173.wienerCircleInvEquiv_mem_wienerPositiveCone`,
  `Papers.arxiv_2512_01173.wienerPositiveConeStarEquiv`,
  `Papers.arxiv_2512_01173.wienerPositiveConeInvEquiv`,
  `Papers.arxiv_2512_01173.wienerPositiveConeInvEquiv_eq_starEquiv`: coincidence of coordinate
  inversion $f(e^{-it})$ and pointwise conjugation $\overline{f}(e^{it})$ on $A(\mathbb{T})_+$.
- `Papers.arxiv_2512_01173.posSemidef_mul_of_norm_eq_one`,
  `Papers.arxiv_2512_01173.posSemidefUnitModulusSubgroup`,
  `Papers.arxiv_2512_01173.posSemidefUnitModulusChar`: unit-modulus multiplicativity
  $f(y x) = f(y) f(x)$, unit-modulus subgroup $\{x \in G \mid \|f(x)\| = 1\}$, and `Circle`-valued
  character restriction for normalized positive-semidefinite kernels on an arbitrary group $G$.
- `Papers.arxiv_2512_01173.posCircleMonomial`,
  `Papers.arxiv_2512_01173.scaledPosCircleMonomial`,
  `Papers.arxiv_2512_01173.spectrum_smul_circleMonomial_subset_scaledCircle`,
  `Papers.arxiv_2512_01173.exists_eq_smul_circleMonomial_of_spectrum_subset_scaledCircle`,
  `Papers.arxiv_2512_01173.exists_eval_eq_mul_zpow_of_spectrum_subset_scaledCircle`: positive
  monomials $\lambda z^n \in A(\mathbb{T})_+$ and characterization of $f \in A(\mathbb{T})_+$ with
  $\sigma(f) \subseteq \lambda \mathbb{T}$.

## Source correspondence

- `arXiv:2512.01173` (`1201.tex`), lines 52–54 (positive cone
  $A(\mathbb{T})_+ = P(\mathbb{T}) \cap A(\mathbb{T})$ and Bochner's theorem):
  `wienerPositiveCone`, `mem_wienerPositiveCone_iff`, `mem_wienerPositiveCone_iff_posSemidef`,
  `mem_wienerPositiveCone_iff_isPositiveDefiniteSub`.
- `arXiv:2512.01173` (`1201.tex`), lines 88–91:
  `posSemidef_mul_of_norm_eq_one`, `posSemidefUnitModulusSubgroup`, `posSemidefUnitModulusChar`,
  `exists_eq_smul_circleMonomial_of_spectrum_subset_scaledCircle`,
  `exists_eval_eq_mul_zpow_of_spectrum_subset_scaledCircle`.
- `arXiv:2512.01173` (`1201.tex`), line 235
  ($f(e^{-it}) = \overline{f}(e^{it})$ on $A(\mathbb{T})_+$):
  `wienerCircleInvEquiv_eq_star_of_mem_wienerPositiveCone`,
  `wienerPositiveConeInvEquiv_eq_starEquiv`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_01173

open Circle DiscreteConvolution Filter Set
open scoped ComplexConjugate ComplexOrder Topology

/-! ### The positive cones $A(\mathbb{T})_+$ and $\ell_1(\mathbb{Z})_+$ -/

/-- The pointed positive cone $A(\mathbb{T})_+ = \{f \in A(\mathbb{T}) \mid \forall n \in
\mathbb{Z},\; \widehat{f}(n) \ge 0\}$ of `wienerCircleSubalgebra`. -/
def wienerPositiveCone : PointedCone ℝ wienerCircleSubalgebra where
  carrier := {f : wienerCircleSubalgebra | ∀ n : ℤ, 0 ≤ circleFourierCoeff (f : Circle → ℂ) n}
  zero_mem' n := by
    rw [← ofConv_wienerCircleFourierEquiv_apply, map_zero, AddLpOneAlgebra.ofConv_zero_apply]
  add_mem' {f g} hf hg n := by
    rw [← ofConv_wienerCircleFourierEquiv_apply, map_add, AddLpOneAlgebra.ofConv_add_apply,
      ofConv_wienerCircleFourierEquiv_apply, ofConv_wienerCircleFourierEquiv_apply]
    exact add_nonneg (hf n) (hg n)
  smul_mem' r f hf n := by
    change 0 ≤ circleFourierCoeff (((r : ℝ) • f : wienerCircleSubalgebra) : Circle → ℂ) n
    have hsmul : ((r : ℝ) • f : wienerCircleSubalgebra) = ((r : ℝ) : ℂ) • f :=
      (algebraMap_smul ℂ (r : ℝ) f).symm
    rw [hsmul, ← ofConv_wienerCircleFourierEquiv_apply, map_smul,
      AddLpOneAlgebra.ofConv_smul_apply, ofConv_wienerCircleFourierEquiv_apply]
    exact mul_nonneg (Complex.zero_le_real.mpr r.2) (hf n)

@[simp, grind =]
theorem mem_wienerPositiveCone_iff {f : wienerCircleSubalgebra} :
    f ∈ wienerPositiveCone ↔ ∀ n : ℤ, 0 ≤ circleFourierCoeff (f : Circle → ℂ) n := by
  rfl

/-- Real-and-imaginary coordinate form of membership in `wienerPositiveCone`. -/
theorem mem_wienerPositiveCone_iff_re_im {f : wienerCircleSubalgebra} :
    f ∈ wienerPositiveCone ↔
      ∀ n : ℤ, 0 ≤ (circleFourierCoeff (f : Circle → ℂ) n).re ∧
        (circleFourierCoeff (f : Circle → ℂ) n).im = 0 := by
  simp only [mem_wienerPositiveCone_iff, Complex.nonneg_iff, eq_comm]

/-- The pointed positive cone $\ell_1(\mathbb{Z})_+ = \{a \in \ell_1(\mathbb{Z}) \mid \forall n \in
\mathbb{Z},\; a_n \ge 0\}$ of `AddLpOneAlgebra ℤ`. -/
def lpOnePositiveCone : PointedCone ℝ (AddLpOneAlgebra ℤ) where
  carrier := {a : AddLpOneAlgebra ℤ | ∀ n : ℤ, 0 ≤ a.ofConv n}
  zero_mem' n := by rw [AddLpOneAlgebra.ofConv_zero_apply]
  add_mem' {a b} ha hb n := by
    rw [AddLpOneAlgebra.ofConv_add_apply]
    exact add_nonneg (ha n) (hb n)
  smul_mem' r a ha n := by
    have hsmul : ((r : ℝ) • a : AddLpOneAlgebra ℤ) = ((r : ℝ) : ℂ) • a :=
      (algebraMap_smul ℂ (r : ℝ) a).symm
    change 0 ≤ (((r : ℝ) • a : AddLpOneAlgebra ℤ)).ofConv n
    rw [hsmul, AddLpOneAlgebra.ofConv_smul_apply]
    exact mul_nonneg (Complex.zero_le_real.mpr r.2) (ha n)

@[simp, grind =]
theorem mem_lpOnePositiveCone_iff {a : AddLpOneAlgebra ℤ} :
    a ∈ lpOnePositiveCone ↔ ∀ n : ℤ, 0 ≤ a.ofConv n := by
  rfl

/-- `wienerCircleFourierEquiv` maps `wienerPositiveCone` bijectively onto `lpOnePositiveCone`. -/
theorem wienerCircleFourierEquiv_mem_lpOnePositiveCone_iff {f : wienerCircleSubalgebra} :
    wienerCircleFourierEquiv f ∈ lpOnePositiveCone ↔ f ∈ wienerPositiveCone := by
  simp

/-! ### Bochner's characterization $A(\mathbb{T})_+ = P(\mathbb{T}) \cap A(\mathbb{T})$ -/

private lemma rootAverage_eq_zero_of_lt {d : ℤ} {k : ℕ} (hd : d ≠ 0) (hlt : d.natAbs < k) :
    (∑ i : Fin k, (Circle.exp (2 * Real.pi * (i : ℝ) / (k : ℝ)) : ℂ) ^ d) = 0 := by
  have hk_pos : 0 < k := (Int.natAbs_pos.mpr hd).trans hlt
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  let ζ : ℂ := (Circle.exp (2 * Real.pi / (k : ℝ)) : ℂ) ^ d
  have hterm : ∀ i : Fin k,
      (Circle.exp (2 * Real.pi * (i : ℝ) / (k : ℝ)) : ℂ) ^ d = ζ ^ (i : ℕ) := fun i ↦ by
    dsimp only [ζ]
    rw [← Circle.coe_zpow, ← Circle.coe_zpow, ← Circle.coe_pow, ← Circle.exp_intCast_mul,
      ← Circle.exp_intCast_mul, ← Circle.exp_natCast_mul]
    congr 2
    ring
  have hsum_eq :
      (∑ i : Fin k, (Circle.exp (2 * Real.pi * (i : ℝ) / (k : ℝ)) : ℂ) ^ d) =
        ∑ i ∈ Finset.range k, ζ ^ i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ζ ^ i) k]
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum_eq]
  have hζ_pow : ζ ^ k = 1 := by
    dsimp only [ζ]
    rw [← Circle.coe_zpow, ← Circle.coe_pow, ← Circle.exp_intCast_mul, ← Circle.exp_natCast_mul]
    have harg : (k : ℝ) * ((d : ℝ) * (2 * Real.pi / (k : ℝ))) = (d : ℝ) * (2 * Real.pi) := by
      field_simp
    rw [harg, Circle.exp_int_mul_two_pi, Circle.coe_one]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have hc : Circle.exp ((d : ℝ) * (2 * Real.pi / (k : ℝ))) = 1 := by
      apply Circle.coe_injective
      rw [Circle.exp_intCast_mul, Circle.coe_zpow]
      exact h1
    obtain ⟨q, hq⟩ := Circle.exp_eq_one.mp hc
    have hmul : (d : ℝ) = (q : ℝ) * (k : ℝ) := by
      have h2pi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
      have hlin : ((d : ℝ) - (q : ℝ) * (k : ℝ)) * (2 * Real.pi) = 0 := by
        have hq' : (d : ℝ) * (2 * Real.pi) = (q : ℝ) * (2 * Real.pi) * (k : ℝ) := by
          rw [← mul_div_assoc] at hq
          exact (div_eq_iff hk_ne).mp hq
        linarith
      linarith [(mul_eq_zero.mp hlin).resolve_right h2pi]
    have hd_eq : d = q * (k : ℤ) := by exact_mod_cast hmul
    have hdvd : k ∣ d.natAbs := by
      refine ⟨q.natAbs, ?_⟩
      rw [hd_eq, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hdvd).not_gt hlt
  have hgeom := mul_geom_sum ζ k
  rw [hζ_pow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)

/-- **Bochner's theorem for the Wiener algebra $A(\mathbb{T})$**: an element
`f : wienerCircleSubalgebra` belongs to `wienerPositiveCone` if and only if its group kernel
`(z, w) ↦ f (z * w⁻¹)` on `Circle` is positive semidefinite (`P(𝕋) ∩ A(𝕋)`). -/
theorem mem_wienerPositiveCone_iff_posSemidef (f : wienerCircleSubalgebra) :
    f ∈ wienerPositiveCone ↔
      Matrix.PosSemidef (fun z w : Circle ↦ (f : C(Circle, ℂ)) (z * w⁻¹)) := by
  have hf_summable := summable_norm_circleFourierCoeff f
  constructor
  · intro hf
    refine ⟨?_, fun x ↦ ?_⟩
    · ext z w
      change star ((f : C(Circle, ℂ)) (w * z⁻¹)) = (f : C(Circle, ℂ)) (z * w⁻¹)
      rw [wienerCircleSubalgebra_eval_eq_tsum f (w * z⁻¹),
        wienerCircleSubalgebra_eval_eq_tsum f (z * w⁻¹)]
      change starRingEnd ℂ (∑' n : ℤ, circleFourierCoeff (f : Circle → ℂ) n *
        ((w * z⁻¹ : Circle) : ℂ) ^ n) = _
      rw [Complex.conj_tsum]
      refine tsum_congr fun n ↦ ?_
      have hc : (starRingEnd ℂ) (circleFourierCoeff (f : Circle → ℂ) n) =
          circleFourierCoeff (f : Circle → ℂ) n :=
        Complex.conj_eq_iff_im.mpr (mem_wienerPositiveCone_iff_re_im.mp hf n).2
      have hz : (starRingEnd ℂ) (((w * z⁻¹ : Circle) : ℂ) ^ n) =
          ((z * w⁻¹ : Circle) : ℂ) ^ n := by
        rw [map_zpow₀, ← Circle.coe_inv_eq_conj, mul_inv_rev, inv_inv]
      rw [map_mul, hc, hz]
    · classical
      let supp : Finset Circle := x.support
      have hterm_hasSum : ∀ z w : Circle,
          HasSum (fun n : ℤ ↦ star (x z) *
            (circleFourierCoeff (f : Circle → ℂ) n * ((z * w⁻¹ : Circle) : ℂ) ^ n) * x w)
            (star (x z) * (f : C(Circle, ℂ)) (z * w⁻¹) * x w) := fun z w ↦ by
        have hf_sum :
            HasSum (fun n : ℤ ↦ circleFourierCoeff (f : Circle → ℂ) n *
              ((z * w⁻¹ : Circle) : ℂ) ^ n) ((f : C(Circle, ℂ)) (z * w⁻¹)) := by
          have hs : Summable fun n : ℤ ↦
              ‖circleFourierCoeff (f : Circle → ℂ) n * ((z * w⁻¹ : Circle) : ℂ) ^ n‖ := by
            simpa [norm_mul, norm_zpow] using hf_summable
          rw [wienerCircleSubalgebra_eval_eq_tsum]
          exact hs.of_norm.hasSum
        simpa only [mul_assoc] using (hf_sum.mul_left (star (x z))).mul_right (x w)
      have hsum_swap :
          HasSum (fun n : ℤ ↦ ∑ z ∈ supp, ∑ w ∈ supp,
              star (x z) *
                (circleFourierCoeff (f : Circle → ℂ) n * ((z * w⁻¹ : Circle) : ℂ) ^ n) * x w)
            (∑ z ∈ supp, ∑ w ∈ supp, star (x z) * (f : C(Circle, ℂ)) (z * w⁻¹) * x w) :=
        hasSum_sum fun z _ ↦ hasSum_sum fun w _ ↦ hterm_hasSum z w
      change 0 ≤ ∑ z ∈ supp, ∑ w ∈ supp, star (x z) * (f : C(Circle, ℂ)) (z * w⁻¹) * x w
      rw [← hsum_swap.tsum_eq]
      let term : ℤ → ℂ := fun n ↦
        ∑ z ∈ supp, ∑ w ∈ supp,
          star (x z) * (circleFourierCoeff (f : Circle → ℂ) n * ((z * w⁻¹ : Circle) : ℂ) ^ n) *
            x w
      have hterm_nonneg : ∀ n : ℤ, 0 ≤ (term n).re ∧ (term n).im = 0 := fun n ↦ by
        let ξ : ℂ := ∑ w ∈ supp, x w * ((w : ℂ) ^ n)⁻¹
        have hfac : term n = circleFourierCoeff (f : Circle → ℂ) n * (star ξ * ξ) := by
          dsimp only [term, ξ]
          rw [star_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          have hzw : ((z * w⁻¹ : Circle) : ℂ) ^ n = (z : ℂ) ^ n * ((w : ℂ) ^ n)⁻¹ := by
            rw [Circle.coe_mul, Circle.coe_inv, mul_zpow, inv_zpow]
          have hstar_z : star (x z * ((z : ℂ) ^ n)⁻¹) = star (x z) * (z : ℂ) ^ n := by
            rw [star_mul, star_inv₀, Complex.star_def, map_zpow₀, ← Circle.coe_inv_eq_conj,
              Circle.coe_inv, inv_zpow, inv_inv, mul_comm]
          rw [hzw, hstar_z]
          ring
        have hξ : star ξ * ξ = ((Complex.normSq ξ : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj]
        obtain ⟨hre, him⟩ := mem_wienerPositiveCone_iff_re_im.mp hf n
        have hc_eq : circleFourierCoeff (f : Circle → ℂ) n =
            ((circleFourierCoeff (f : Circle → ℂ) n).re : ℂ) :=
          Complex.ext rfl him
        rw [hfac, hξ, hc_eq, ← Complex.ofReal_mul]
        exact ⟨mul_nonneg hre (Complex.normSq_nonneg ξ), Complex.ofReal_im _⟩
      rw [Complex.nonneg_iff]
      have hsum_term : Summable term := hsum_swap.summable
      have hre_tsum : (∑' n : ℤ, term n).re = ∑' n : ℤ, (term n).re :=
        Complex.re_tsum hsum_term
      have him_tsum : (∑' n : ℤ, term n).im = ∑' n : ℤ, (term n).im :=
        Complex.im_tsum hsum_term
      refine ⟨?_, ?_⟩
      · rw [hre_tsum]
        exact tsum_nonneg fun n ↦ (hterm_nonneg n).1
      · rw [him_tsum]
        simp [fun n ↦ (hterm_nonneg n).2]
  · intro hpd n
    let zOf : ∀ N : ℕ, Fin (N + 1) → Circle := fun N j ↦
      Circle.exp (2 * Real.pi * (j : ℝ) / ((N + 1 : ℕ) : ℝ))
    let S : ℕ → ℤ → ℂ := fun N d ↦
      (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1), (zOf N j : ℂ) ^ d
    have hS_norm : ∀ (N : ℕ) (d : ℤ), ‖S N d‖ ≤ 1 := fun N d ↦ by
      dsimp only [S]
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hpos.le)).trans ?_
      have hcard : (∑ j : Fin (N + 1), ‖(zOf N j : ℂ) ^ d‖) = ((N + 1 : ℕ) : ℝ) := by
        simp [← Circle.coe_zpow]
      rw [hcard, inv_mul_cancel₀ hpos.ne']
    have hS_zero : ∀ N : ℕ, S N 0 = 1 := fun N ↦ by
      dsimp only [S]
      have hne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      have hsum_one : (∑ _j : Fin (N + 1), ((1 : ℂ))) = ((N + 1 : ℕ) : ℂ) := by simp
      simp only [zpow_zero, hsum_one, inv_mul_cancel₀ hne]
    have hS_vanish : ∀ (N : ℕ) {d : ℤ}, d ≠ 0 → d.natAbs < N + 1 → S N d = 0 :=
      fun N d hd hlt ↦ by
        dsimp only [S]
        rw [rootAverage_eq_zero_of_lt hd hlt, mul_zero]
    let Q : ℕ → ℂ := fun N ↦
      ∑' m : ℤ, circleFourierCoeff (f : Circle → ℂ) m * (S N (m - n) * star (S N (m - n)))
    have hQ_nonneg : ∀ N : ℕ, 0 ≤ Q N := fun N ↦ by
      let M : Matrix Circle Circle ℂ := fun z w ↦ (f : C(Circle, ℂ)) (z * w⁻¹)
      let c : Fin (N + 1) → ℂ := fun j ↦ (((N + 1 : ℕ) : ℂ))⁻¹ * (zOf N j : ℂ) ^ n
      have hsub := Matrix.PosSemidef.submatrix (M := M) hpd (zOf N)
      let x : Fin (N + 1) →₀ ℂ := Finsupp.equivFunOnFinite.symm c
      have hx_nonneg := hsub.2 x
      have hx_eq :
          (x.sum fun i xi ↦ x.sum fun j xj ↦
            star xi * M.submatrix (zOf N) (zOf N) i j * xj) =
            ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
              star (c i) * (f : C(Circle, ℂ)) (zOf N i * (zOf N j)⁻¹) * c j := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finsupp.sum_fintype _ _ (by simp)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.submatrix_apply]
        rfl
      rw [hx_eq] at hx_nonneg
      have hterm_hasSum : ∀ i j : Fin (N + 1),
          HasSum (fun m : ℤ ↦
              star (c i) *
                (circleFourierCoeff (f : Circle → ℂ) m *
                  ((zOf N i * (zOf N j)⁻¹ : Circle) : ℂ) ^ m) * c j)
            (star (c i) * (f : C(Circle, ℂ)) (zOf N i * (zOf N j)⁻¹) * c j) := fun i j ↦ by
        have hf_sum :
            HasSum (fun m : ℤ ↦ circleFourierCoeff (f : Circle → ℂ) m *
              ((zOf N i * (zOf N j)⁻¹ : Circle) : ℂ) ^ m)
              ((f : C(Circle, ℂ)) (zOf N i * (zOf N j)⁻¹)) := by
          have hs : Summable fun m : ℤ ↦
              ‖circleFourierCoeff (f : Circle → ℂ) m *
                ((zOf N i * (zOf N j)⁻¹ : Circle) : ℂ) ^ m‖ := by
            simpa [norm_mul, norm_zpow] using hf_summable
          rw [wienerCircleSubalgebra_eval_eq_tsum]
          exact hs.of_norm.hasSum
        simpa only [mul_assoc] using (hf_sum.mul_left (star (c i))).mul_right (c j)
      have hswap :
          HasSum (fun m : ℤ ↦ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
              star (c i) *
                (circleFourierCoeff (f : Circle → ℂ) m *
                  ((zOf N i * (zOf N j)⁻¹ : Circle) : ℂ) ^ m) * c j)
            (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
              star (c i) * (f : C(Circle, ℂ)) (zOf N i * (zOf N j)⁻¹) * c j) :=
        hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ hterm_hasSum i j
      have hQ_eq :
          Q N = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            star (c i) * (f : C(Circle, ℂ)) (zOf N i * (zOf N j)⁻¹) * c j := by
        have hS_def : ∀ d : ℤ,
            S N d = (((N + 1 : ℕ) : ℂ))⁻¹ * ∑ j : Fin (N + 1), (zOf N j : ℂ) ^ d :=
          fun _ ↦ rfl
        have hc_def : ∀ k : Fin (N + 1),
            c k = (((N + 1 : ℕ) : ℂ))⁻¹ * (zOf N k : ℂ) ^ n := fun _ ↦ rfl
        rw [← hswap.tsum_eq]
        refine tsum_congr fun m ↦ ?_
        rw [hS_def, star_mul, star_inv₀, star_natCast, star_sum,
          mul_comm (∑ j : Fin (N + 1), star ((zOf N j : ℂ) ^ (m - n))) _,
          Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hc_def i, hc_def j]
        have hci' : star (((((N + 1 : ℕ) : ℂ))⁻¹ * (zOf N i : ℂ) ^ n)) =
            (zOf N i : ℂ) ^ (-n) * (((N + 1 : ℕ) : ℂ))⁻¹ := by
          rw [star_mul, star_inv₀, star_natCast, Complex.star_def, map_zpow₀,
            ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow, zpow_neg]
        have hzj : star ((zOf N j : ℂ) ^ (m - n)) = (zOf N j : ℂ) ^ (-(m - n)) := by
          rw [Complex.star_def, map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow,
            zpow_neg]
        have hpow_i : (zOf N i : ℂ) ^ (-n) * (zOf N i : ℂ) ^ m = (zOf N i : ℂ) ^ (m - n) := by
          rw [← zpow_add₀ (Circle.coe_ne_zero _), sub_eq_add_neg, add_comm]
        have hpow_j :
            ((zOf N j : ℂ))⁻¹ ^ m * (zOf N j : ℂ) ^ n = (zOf N j : ℂ) ^ (-(m - n)) := by
          rw [inv_zpow, ← zpow_neg, ← zpow_add₀ (Circle.coe_ne_zero _)]
          congr 1
          lia
        have hprod : ((zOf N i * (zOf N j)⁻¹ : Circle) : ℂ) ^ m =
            (zOf N i : ℂ) ^ m * ((zOf N j : ℂ))⁻¹ ^ m := by
          rw [Circle.coe_mul, Circle.coe_inv, mul_zpow]
        rw [hci', hzj, hprod, ← hpow_i, ← hpow_j]
        ring
      rwa [hQ_eq]
    have htend : Tendsto Q atTop (𝓝 (circleFourierCoeff (f : Circle → ℂ) n)) := by
      let limFun : ℤ → ℂ := fun m ↦ if m = n then circleFourierCoeff (f : Circle → ℂ) n else 0
      have hlim_self : limFun n = circleFourierCoeff (f : Circle → ℂ) n :=
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
      have hlim_ne : ∀ {m : ℤ}, m ≠ n → limFun m = 0 := fun hmn ↦
        ite_eq_right_iff.mpr fun h ↦ (hmn h).elim
      have htsum_lim : (∑' m : ℤ, limFun m) = circleFourierCoeff (f : Circle → ℂ) n := by
        rw [tsum_eq_single n (fun m hm ↦ hlim_ne hm), hlim_self]
      rw [← htsum_lim]
      refine tendsto_tsum_of_dominated_convergence hf_summable (fun m ↦ ?_)
        (Filter.Eventually.of_forall fun N m ↦ ?_)
      · by_cases hmn : m = n
        · subst hmn
          rw [hlim_self]
          simp only [sub_self, hS_zero, star_one, mul_one]
          exact tendsto_const_nhds
        · rw [hlim_ne hmn]
          refine tendsto_atTop_of_eventually_const (i₀ := (m - n).natAbs) fun N hN ↦ ?_
          rw [hS_vanish N (sub_ne_zero.mpr hmn) (Nat.lt_succ_of_le hN), zero_mul, mul_zero]
      · rw [norm_mul, norm_mul, norm_star]
        have hle1 : ‖S N (m - n)‖ * ‖S N (m - n)‖ ≤ 1 := by
          nlinarith [norm_nonneg (S N (m - n)), hS_norm N (m - n)]
        exact mul_le_of_le_one_right (norm_nonneg _) hle1
    rw [Complex.nonneg_iff]
    have hre : Tendsto (fun N : ℕ ↦ (Q N).re) atTop
        (𝓝 (circleFourierCoeff (f : Circle → ℂ) n).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp htend
    have him : Tendsto (fun N : ℕ ↦ (Q N).im) atTop
        (𝓝 (circleFourierCoeff (f : Circle → ℂ) n).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp htend
    refine ⟨ge_of_tendsto' hre fun N ↦ (Complex.nonneg_iff.mp (hQ_nonneg N)).1, ?_⟩
    exact (tendsto_nhds_unique him
      (by simp [fun N ↦ ((Complex.nonneg_iff.mp (hQ_nonneg N)).2).symm])).symm

private lemma toCircle_two_pi_eq_homeomorphCircle' (x : AddCircle (2 * Real.pi)) :
    AddCircle.toCircle x = AddCircle.homeomorphCircle' x := by
  induction x using QuotientAddGroup.induction_on with
  | H θ =>
    rw [AddCircle.toCircle_apply_mk, AddCircle.homeomorphCircle'_apply_mk,
      div_self Real.two_pi_pos.ne', one_mul]

/-- Equivalence of `wienerPositiveCone` with `TauCeti.IsPositiveDefiniteSub` upon pulling back to
`AddCircle (2 * Real.pi)`. -/
theorem mem_wienerPositiveCone_iff_isPositiveDefiniteSub (f : wienerCircleSubalgebra) :
    f ∈ wienerPositiveCone ↔
      TauCeti.IsPositiveDefiniteSub ((f : C(Circle, ℂ)) ∘ AddCircle.homeomorphCircle') := by
  rw [mem_wienerPositiveCone_iff_posSemidef, TauCeti.isPositiveDefiniteSub_iff_posSemidef]
  let M : Matrix Circle Circle ℂ := Matrix.of fun z w ↦ (f : C(Circle, ℂ)) (z * w⁻¹)
  let N : Matrix (AddCircle (2 * Real.pi)) (AddCircle (2 * Real.pi)) ℂ :=
    Matrix.of fun a b ↦ ((f : C(Circle, ℂ)) ∘ AddCircle.homeomorphCircle') (a - b)
  change M.PosSemidef ↔ N.PosSemidef
  have hMN : N = M.submatrix AddCircle.homeomorphCircle' AddCircle.homeomorphCircle' :=
    Matrix.ext fun x y ↦ by
      rw [Matrix.submatrix_apply]
      change (f : C(Circle, ℂ)) (AddCircle.homeomorphCircle' (x - y)) =
        (f : C(Circle, ℂ)) (AddCircle.homeomorphCircle' x * (AddCircle.homeomorphCircle' y)⁻¹)
      congr 1
      rw [← toCircle_two_pi_eq_homeomorphCircle', sub_eq_add_neg, AddCircle.toCircle_add,
        AddCircle.toCircle_neg, toCircle_two_pi_eq_homeomorphCircle',
        toCircle_two_pi_eq_homeomorphCircle']
  constructor
  · intro hM
    rw [hMN]
    exact hM.submatrix AddCircle.homeomorphCircle'
  · intro hN
    have hNM : M = N.submatrix AddCircle.homeomorphCircle'.symm AddCircle.homeomorphCircle'.symm :=
      Matrix.ext fun z w ↦ by
        rw [hMN, Matrix.submatrix_apply, Matrix.submatrix_apply, Homeomorph.apply_symm_apply,
          Homeomorph.apply_symm_apply]
    rw [hNM]
    exact hN.submatrix AddCircle.homeomorphCircle'.symm

/-! ### Coincidence of coordinate inversion and pointwise conjugation on $A(\mathbb{T})_+$ -/

/-- On `wienerPositiveCone`, coordinate inversion `f(z⁻¹)` agrees with pointwise complex
conjugation `star f`. -/
theorem wienerCircleInvEquiv_eq_star_of_mem_wienerPositiveCone {f : wienerCircleSubalgebra}
    (hf : f ∈ wienerPositiveCone) :
    wienerCircleInvEquiv f = star f := by
  refine wienerCircleSubalgebra_ext_fourierCoeff fun n ↦ ?_
  rw [circleFourierCoeff_wienerCircleInvEquiv, circleFourierCoeff_coe_star]
  exact (Complex.conj_eq_iff_im.mpr (mem_wienerPositiveCone_iff_re_im.mp hf (-n)).2).symm

/-- `wienerPositiveCone` is closed under pointwise complex conjugation `star`. -/
theorem star_mem_wienerPositiveCone {f : wienerCircleSubalgebra} (hf : f ∈ wienerPositiveCone) :
    star f ∈ wienerPositiveCone := by
  intro n
  rw [circleFourierCoeff_coe_star]
  have h := hf (-n)
  have hconj : star (circleFourierCoeff (f : Circle → ℂ) (-n)) =
      circleFourierCoeff (f : Circle → ℂ) (-n) :=
    Complex.conj_eq_iff_im.mpr (mem_wienerPositiveCone_iff_re_im.mp hf (-n)).2
  rwa [hconj]

/-- `wienerPositiveCone` is closed under coordinate inversion `wienerCircleInvEquiv`. -/
theorem wienerCircleInvEquiv_mem_wienerPositiveCone {f : wienerCircleSubalgebra}
    (hf : f ∈ wienerPositiveCone) :
    wienerCircleInvEquiv f ∈ wienerPositiveCone := by
  rw [wienerCircleInvEquiv_eq_star_of_mem_wienerPositiveCone hf]
  exact star_mem_wienerPositiveCone hf

/-- Pointwise conjugation bundled as an involutive additive equivalence of `wienerPositiveCone`. -/
def wienerPositiveConeStarEquiv : wienerPositiveCone ≃+ wienerPositiveCone where
  toFun f := ⟨star (f : wienerCircleSubalgebra), star_mem_wienerPositiveCone f.2⟩
  invFun f := ⟨star (f : wienerCircleSubalgebra), star_mem_wienerPositiveCone f.2⟩
  left_inv f := by ext z; simp
  right_inv f := by ext z; simp
  map_add' f g := by ext z; simp

@[simp]
theorem coe_wienerPositiveConeStarEquiv_apply (f : wienerPositiveCone) :
    (wienerPositiveConeStarEquiv f : wienerCircleSubalgebra) = star (f : wienerCircleSubalgebra) :=
  by rfl

/-- Coordinate inversion bundled as an involutive additive equivalence of `wienerPositiveCone`. -/
def wienerPositiveConeInvEquiv : wienerPositiveCone ≃+ wienerPositiveCone where
  toFun f := ⟨wienerCircleInvEquiv (f : wienerCircleSubalgebra),
    wienerCircleInvEquiv_mem_wienerPositiveCone f.2⟩
  invFun f := ⟨wienerCircleInvEquiv (f : wienerCircleSubalgebra),
    wienerCircleInvEquiv_mem_wienerPositiveCone f.2⟩
  left_inv f := Subtype.ext (wienerCircleInvEquiv_involutive f.1)
  right_inv f := Subtype.ext (wienerCircleInvEquiv_involutive f.1)
  map_add' f g := Subtype.ext (map_add wienerCircleInvEquiv f.1 g.1)

@[simp]
theorem coe_wienerPositiveConeInvEquiv_apply (f : wienerPositiveCone) :
    (wienerPositiveConeInvEquiv f : wienerCircleSubalgebra) =
      wienerCircleInvEquiv (f : wienerCircleSubalgebra) :=
  by rfl

/-- On `wienerPositiveCone`, coordinate inversion and pointwise conjugation coincide. -/
theorem wienerPositiveConeInvEquiv_eq_starEquiv (f : wienerPositiveCone) :
    wienerPositiveConeInvEquiv f = wienerPositiveConeStarEquiv f :=
  Subtype.ext (wienerCircleInvEquiv_eq_star_of_mem_wienerPositiveCone f.2)

/-! ### Unit-modulus characters and scaled-circle monomial rigidity -/

private lemma posSemidef_inv_eq_star {G : Type*} [Group G] {f : G → ℂ}
    (hpd : Matrix.PosSemidef (fun z w : G ↦ f (z * w⁻¹))) (z : G) :
    f z⁻¹ = star (f z) := by
  let M : Matrix G G ℂ := fun z w ↦ f (z * w⁻¹)
  have hM_pd : M.PosSemidef := hpd
  have hherm := congrFun (congrFun hM_pd.1 1) z
  rw [Matrix.conjTranspose_apply] at hherm
  change star (f (z * 1⁻¹)) = f (1 * z⁻¹) at hherm
  rw [inv_one, mul_one, one_mul] at hherm
  exact hherm.symm

/-- If `f : G → ℂ` on a group `G` defines a positive-semidefinite kernel `(z, w) ↦ f (z * w⁻¹)`
with `f 1 = 1` and `‖f x‖ = 1` at `x : G`, then `f (y * x) = f y * f x` for all `y : G`. -/
theorem posSemidef_mul_of_norm_eq_one {G : Type*} [Group G] {f : G → ℂ}
    (hpd : Matrix.PosSemidef (fun z w : G ↦ f (z * w⁻¹))) (hf1 : f 1 = 1)
    {x : G} (hx : ‖f x‖ = 1) (y : G) :
    f (y * x) = f y * f x := by
  let M : Matrix G G ℂ := fun z w ↦ f (z * w⁻¹)
  have hM_pd : M.PosSemidef := hpd
  let d : ℂ := f (y * x) - f y * f x
  let e : Fin 3 → G := fun | 0 => 1 | 1 => x | 2 => y * x
  let c : Fin 3 → ℂ := fun | 0 => 1 | 1 => -f x | 2 => -d
  have hsub := hM_pd.submatrix e
  have hquad := hsub.2 (Finsupp.equivFunOnFinite.symm c)
  have hsum :
      ((Finsupp.equivFunOnFinite.symm c).sum fun i xi ↦
        (Finsupp.equivFunOnFinite.symm c).sum fun j xj ↦
          star xi * M.submatrix e e i j * xj) =
        ∑ i : Fin 3, ∑ j : Fin 3, star (c i) * f (e i * (e j)⁻¹) * c j := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.submatrix_apply]
    rfl
  rw [hsum] at hquad
  have hnormSq_x : star (f x) * f x = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hx, one_pow,
      Complex.ofReal_one]
  have hnormSq_d : star d * d = ((Complex.normSq d : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have hyx_inv : (y * x)⁻¹ = x⁻¹ * y⁻¹ := mul_inv_rev y x
  have hx_yx_inv : x * (y * x)⁻¹ = y⁻¹ := by rw [hyx_inv, mul_inv_cancel_left]
  have hyx_x_inv : (y * x) * x⁻¹ = y := mul_inv_cancel_right y x
  have hcalc :
      (∑ i : Fin 3, ∑ j : Fin 3, star (c i) * f (e i * (e j)⁻¹) * c j) = -star d * d := by
    simp only [Fin.sum_univ_three]
    dsimp only [e, c]
    simp only [inv_one, mul_one, one_mul, mul_inv_cancel, hf1, hx_yx_inv, hyx_x_inv,
      posSemidef_inv_eq_star hpd x, posSemidef_inv_eq_star hpd (y * x),
      posSemidef_inv_eq_star hpd y, star_one, star_neg]
    have hst_d : star d = star (f (y * x)) - star (f x) * star (f y) := by
      dsimp only [d]
      rw [star_sub, star_mul, mul_comm]
    linear_combination -hnormSq_x + d * hst_d
  rw [hcalc, neg_mul, hnormSq_d, ← Complex.ofReal_neg, Complex.zero_le_real] at hquad
  have hd0 : Complex.normSq d = 0 := le_antisymm (by linarith) (Complex.normSq_nonneg d)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hd0)

/-- For a normalized positive-semidefinite group kernel `(z, w) ↦ f (z * w⁻¹)` (`f 1 = 1`), the
unit-modulus locus `{x : G | ‖f x‖ = 1}` is a subgroup of `G`. -/
def posSemidefUnitModulusSubgroup {G : Type*} [Group G] {f : G → ℂ}
    (hpd : Matrix.PosSemidef (fun z w : G ↦ f (z * w⁻¹))) (hf1 : f 1 = 1) : Subgroup G where
  carrier := {x : G | ‖f x‖ = 1}
  one_mem' := by simp [hf1]
  mul_mem' {a b} ha hb := by
    change ‖f (a * b)‖ = 1
    rw [posSemidef_mul_of_norm_eq_one hpd hf1 hb a, norm_mul, ha, hb, mul_one]
  inv_mem' {a} ha := by
    change ‖f a⁻¹‖ = 1
    rw [posSemidef_inv_eq_star hpd a, norm_star]
    exact ha

@[simp, grind =]
theorem mem_posSemidefUnitModulusSubgroup_iff {G : Type*} [Group G] {f : G → ℂ}
    {hpd : Matrix.PosSemidef (fun z w : G ↦ f (z * w⁻¹))} {hf1 : f 1 = 1} {x : G} :
    x ∈ posSemidefUnitModulusSubgroup hpd hf1 ↔ ‖f x‖ = 1 := by
  rfl

/-- A normalized positive-semidefinite function `f : G → ℂ` (`f 1 = 1`) restricts to a
`Circle`-valued group homomorphism (character) on `posSemidefUnitModulusSubgroup hpd hf1`. -/
def posSemidefUnitModulusChar {G : Type*} [Group G] {f : G → ℂ}
    (hpd : Matrix.PosSemidef (fun z w : G ↦ f (z * w⁻¹))) (hf1 : f 1 = 1) :
    posSemidefUnitModulusSubgroup hpd hf1 →* Circle where
  toFun x := ⟨f x.1, mem_sphere_zero_iff_norm.mpr x.2⟩
  map_one' := Subtype.ext hf1
  map_mul' a b := Subtype.ext (posSemidef_mul_of_norm_eq_one hpd hf1 b.2 a.1)

@[simp]
theorem coe_posSemidefUnitModulusChar_apply {G : Type*} [Group G] {f : G → ℂ}
    (hpd : Matrix.PosSemidef (fun z w : G ↦ f (z * w⁻¹))) (hf1 : f 1 = 1)
    (x : posSemidefUnitModulusSubgroup hpd hf1) :
    (posSemidefUnitModulusChar hpd hf1 x : ℂ) = f x.1 := by
  rfl

/-- Every Fourier monomial `circleMonomial n` belongs to `wienerPositiveCone`. -/
theorem circleMonomial_mem_wienerPositiveCone (n : ℤ) :
    circleMonomial n ∈ wienerPositiveCone := by
  intro m
  by_cases hmn : m = n
  · subst hmn
    rw [circleFourierCoeff_circleMonomial_self]
    exact zero_le_one
  · rw [circleFourierCoeff_circleMonomial_of_ne hmn]

/-- The `n`-th Fourier monomial bundled as an element of `wienerPositiveCone`. -/
def posCircleMonomial (n : ℤ) : wienerPositiveCone :=
  ⟨circleMonomial n, circleMonomial_mem_wienerPositiveCone n⟩

@[simp]
theorem coe_posCircleMonomial (n : ℤ) :
    (posCircleMonomial n : wienerCircleSubalgebra) = circleMonomial n := by
  rfl

/-- The scaled Fourier monomial `r • z ^ n` (`0 ≤ r`) bundled in `wienerPositiveCone`. -/
def scaledPosCircleMonomial (r : ℝ) (hr : 0 ≤ r) (n : ℤ) : wienerPositiveCone :=
  (⟨r, hr⟩ : Nonneg ℝ) • posCircleMonomial n

@[simp]
theorem coe_scaledPosCircleMonomial (r : ℝ) (hr : 0 ≤ r) (n : ℤ) :
    (scaledPosCircleMonomial r hr n : wienerCircleSubalgebra) = (r : ℂ) • circleMonomial n := by
  change ((r : ℝ) • circleMonomial n : wienerCircleSubalgebra) = (r : ℂ) • circleMonomial n
  exact (algebraMap_smul ℂ r (circleMonomial n)).symm

/-- Pointwise evaluation of `scaledPosCircleMonomial r hr n` at `z : Circle`. -/
theorem coe_scaledPosCircleMonomial_apply (r : ℝ) (hr : 0 ≤ r) (n : ℤ) (z : Circle) :
    (((scaledPosCircleMonomial r hr n : wienerPositiveCone) : wienerCircleSubalgebra) :
      C(Circle, ℂ)) z = (r : ℂ) * (z : ℂ) ^ n := by
  rw [coe_scaledPosCircleMonomial]
  simp

/-- The spectrum of `(r : ℂ) • circleMonomial n` is contained in `scaledCircle r`. -/
theorem spectrum_smul_circleMonomial_subset_scaledCircle (r : ℝ) (n : ℤ) :
    spectrum ℂ ((r : ℂ) • circleMonomial n) ⊆ scaledCircle r := by
  rw [spectrum_wienerCircleSubalgebra_eq_range]
  rintro w ⟨z, rfl⟩
  rw [mem_scaledCircle_iff]
  refine ⟨z ^ n, ?_⟩
  simp [Circle.coe_zpow]

/-- If `0 < r`, `f ∈ wienerPositiveCone`, and `spectrum ℂ f ⊆ scaledCircle r`, then `f` is a
scaled monomial `(r : ℂ) • circleMonomial n` for some integer `n : ℤ`. -/
theorem exists_eq_smul_circleMonomial_of_spectrum_subset_scaledCircle {r : ℝ} (hr : 0 < r)
    {f : wienerCircleSubalgebra} (hf : f ∈ wienerPositiveCone)
    (hspec : spectrum ℂ f ⊆ scaledCircle r) :
    ∃ n : ℤ, f = (r : ℂ) • circleMonomial n := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hnorm : ∀ z : Circle, ‖(f : C(Circle, ℂ)) z‖ = r := fun z ↦
    (mem_scaledCircle_iff_norm_eq hr.le).mp
      (hspec (spectrum_wienerCircleSubalgebra_eq_range f ▸ mem_range_self z))
  let g : wienerCircleSubalgebra := ((r⁻¹ : ℝ) : ℂ) • f
  have hg_mem : g ∈ wienerPositiveCone := by
    have hsmul : g = (r⁻¹ : ℝ) • f := algebraMap_smul ℂ r⁻¹ f
    rw [hsmul]
    exact wienerPositiveCone.smul_mem (inv_nonneg.mpr hr.le) hf
  have hg_pd : Matrix.PosSemidef (fun z w : Circle ↦ (g : C(Circle, ℂ)) (z * w⁻¹)) :=
    (mem_wienerPositiveCone_iff_posSemidef g).mp hg_mem
  have hg_norm : ∀ z : Circle, ‖(g : C(Circle, ℂ)) z‖ = 1 := fun z ↦ by
    change ‖((r⁻¹ : ℝ) : ℂ) * (f : C(Circle, ℂ)) z‖ = 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hnorm z,
      inv_mul_cancel₀ hr.ne']
  have hg1 : (g : C(Circle, ℂ)) 1 = 1 := by
    let cg : ℤ → ℝ := fun m ↦ (circleFourierCoeff (g : Circle → ℂ) m).re
    have hcg_nonneg : ∀ m : ℤ, 0 ≤ cg m := fun m ↦ (mem_wienerPositiveCone_iff_re_im.mp hg_mem m).1
    have hcg_eq : ∀ m : ℤ, circleFourierCoeff (g : Circle → ℂ) m = (cg m : ℂ) := fun m ↦
      Complex.ext rfl (mem_wienerPositiveCone_iff_re_im.mp hg_mem m).2
    have hval1 : (g : C(Circle, ℂ)) 1 = ((∑' m : ℤ, cg m : ℝ) : ℂ) := by
      rw [wienerCircleSubalgebra_eval_eq_tsum g 1, Complex.ofReal_tsum]
      exact tsum_congr fun m ↦ by rw [hcg_eq m, Circle.coe_one, one_zpow, mul_one]
    have hn1 := hg_norm 1
    rw [hval1, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg hcg_nonneg)] at hn1
    rw [hval1, hn1, Complex.ofReal_one]
  have hg_mul : ∀ y x : Circle,
      (g : C(Circle, ℂ)) (y * x) = (g : C(Circle, ℂ)) y * (g : C(Circle, ℂ)) x :=
    fun y x ↦ by
      have hx : x ∈ posSemidefUnitModulusSubgroup hg_pd hg1 := hg_norm x
      have hy : y ∈ posSemidefUnitModulusSubgroup hg_pd hg1 := hg_norm y
      have hch := map_mul (posSemidefUnitModulusChar hg_pd hg1) ⟨y, hy⟩ ⟨x, hx⟩
      exact congrArg (fun u : Circle ↦ (u : ℂ)) hch
  have hex_coeff : ∃ n : ℤ, circleFourierCoeff (g : Circle → ℂ) n ≠ 0 := by
    by_contra! hall
    have h0 : (g : C(Circle, ℂ)) 1 = 0 := by
      rw [wienerCircleSubalgebra_eval_eq_tsum g 1]
      simp [hall]
    exact one_ne_zero (hg1.symm.trans h0)
  obtain ⟨n, hn_ne⟩ := hex_coeff
  have hg_eval : ∀ x : Circle, (g : C(Circle, ℂ)) x = (x : ℂ) ^ n := fun x ↦ by
    let aRot : AddLpOneAlgebra ℤ := AddLpOneAlgebra.toConv
      ⟨fun m : ℤ ↦ circleFourierCoeff (g : Circle → ℂ) m * (x : ℂ) ^ m, by
        refine memℓp_gen ?_
        simp only [ENNReal.toReal_one, Real.rpow_one, norm_mul, norm_zpow, Circle.norm_coe,
          one_zpow, mul_one]
        exact summable_norm_circleFourierCoeff g⟩
    have hsymm_eq : wienerCircleFourierEquiv.symm aRot = ((g : C(Circle, ℂ)) x) • g := by
      ext y
      rw [coe_wienerCircleFourierEquiv_symm_apply, AddLpOneAlgebra.circleCharAlgHom_apply]
      change (∑' m : ℤ, (circleFourierCoeff (g : Circle → ℂ) m * (x : ℂ) ^ m) * (y : ℂ) ^ m) =
        (g : C(Circle, ℂ)) x * (g : C(Circle, ℂ)) y
      rw [mul_comm ((g : C(Circle, ℂ)) x), ← hg_mul y x,
        wienerCircleSubalgebra_eval_eq_tsum g (y * x)]
      refine tsum_congr fun m ↦ ?_
      rw [Circle.coe_mul, mul_zpow]
      ring
    have haRot_eq : aRot = wienerCircleFourierEquiv (((g : C(Circle, ℂ)) x) • g) := by
      rw [← hsymm_eq, StarAlgEquiv.apply_symm_apply]
    have hcoeff_n := congrArg (fun a : AddLpOneAlgebra ℤ ↦ a.ofConv n) haRot_eq
    change circleFourierCoeff (g : Circle → ℂ) n * (x : ℂ) ^ n = _ at hcoeff_n
    rw [map_smul, AddLpOneAlgebra.ofConv_smul_apply, ofConv_wienerCircleFourierEquiv_apply,
      mul_comm ((g : C(Circle, ℂ)) x)] at hcoeff_n
    exact (mul_left_cancel₀ hn_ne hcoeff_n).symm
  have hg_mon : g = circleMonomial n := by
    ext x
    rw [hg_eval x, coe_circleMonomial_apply]
  refine ⟨n, ?_⟩
  calc
    f = (r : ℂ) • g := by
      dsimp only [g]
      rw [smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hr_ne, one_smul]
    _ = (r : ℂ) • circleMonomial n := by rw [hg_mon]

/-- Pointwise evaluation form of `exists_eq_smul_circleMonomial_of_spectrum_subset_scaledCircle`. -/
theorem exists_eval_eq_mul_zpow_of_spectrum_subset_scaledCircle {r : ℝ} (hr : 0 < r)
    (f : wienerPositiveCone)
    (hspec : spectrum ℂ (f : wienerCircleSubalgebra) ⊆ scaledCircle r) :
    ∃ n : ℤ, ∀ z : Circle, (((f : wienerPositiveCone) : wienerCircleSubalgebra) : C(Circle, ℂ)) z =
      (r : ℂ) * (z : ℂ) ^ n := by
  obtain ⟨n, hn⟩ := exists_eq_smul_circleMonomial_of_spectrum_subset_scaledCircle hr f.2 hspec
  refine ⟨n, fun z ↦ ?_⟩
  rw [hn]
  simp

end Papers.arxiv_2512_01173

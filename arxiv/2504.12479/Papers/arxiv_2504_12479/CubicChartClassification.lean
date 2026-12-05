module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim Gritskov, Andrey Losev,
   "Perturbations vs deformations", arXiv:2504.12479 (v1), https://arxiv.org/abs/2504.12479v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12479.CubicSymmetrization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cubic Perturbative Chart Classification and Sphere Benchmark (`arXiv:2504.12479v1`)

This module completes Section 2.2 of Maksim Gritskov and Andrey Losev, *Perturbations vs.
Deformations* (`arXiv:2504.12479v1`): the characterization of $\mathrm{S}_3$-invariant third-order
deformational charts (`cubicDefAnsatz_isInvariant_iff`), the completeness of `cubicPertAnsatz` and
`cubicPertGeneralAnsatz` over $\mathrm{Pert}_{n,3}(\lambda)$, and a concrete non-vacuous smooth
quadric witness on the unit $2$-sphere $S^2 \subset \mathbb{Q}^3$.

## Main declarations

- **$\mathrm{S}_3$-invariance & perturbative completeness**: `cubicDefAnsatz_isInvariant_iff`,
  `exists_cubicPertGeneralAnsatz_eq_of_aeval_eq_zero`,
  `exists_cubicPertAnsatz_eq_of_aeval_eq_zero`.
- **Smooth quadric witness ($S^2 \subset \mathbb{Q}^3$)**: `spherePoly`, `sphereBasePoint`,
  `sphereTangentBasis`, `spherePoly_totalDegree`, `eval_sphereBasePoint`,
  `polyGrad_sphereBasePoint`, `dotProd_polyGrad_sphereBasePoint`, `sphereTangentBasis_orthog`,
  `sphereTangentBasis_linearIndependent`, `sphereTangentBasis_span`,
  `sphere_cubicPertAnsatz_aeval_eq_zero`, `sphere_cubicDefAnsatz_invariant_and_sol`.

## Source correspondence

- `main.tex` (`arXiv:2504.12479v1`): Section 2.2 (lines 175–183
  and 193–214), including $\mathrm{S}_3$-invariance (line 193) and third-order perturbative chart
  classification.

## Formalization Notes

- None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_12479

/-! ### Section 1: $\mathrm{S}_3$-Invariance and Completeness of Cubic Perturbative Charts -/

/-- Characterization of $\mathrm{S}_3$-invariance of `cubicDefAnsatz` when `e` is linearly
independent over $K$: invariance under permutations $\epsilon_i^\alpha \mapsto
\epsilon_{\sigma(i)}^\alpha$ holds if and only if $s = t = u$, $A = B = C$, $A$ is symmetric in
its two lower indices, and $D$ is $\mathrm{S}_3$-symmetric in its three lower indices. -/
theorem cubicDefAnsatz_isInvariant_iff {N n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (e s t u : Fin n → Fin N → K)
    (he_lin : LinearIndependent K e)
    (A B C : Fin n → Fin n → Fin n → K) (D : Fin n → Fin n → Fin n → Fin n → K) :
    (∀ (σ : Equiv.Perm (Fin 3)) (a : Fin N),
      σ • cubicDefAnsatz F xStar e s t u A B C D a =
        cubicDefAnsatz F xStar e s t u A B C D a) ↔
      s = t ∧ t = u ∧ A = B ∧ B = C ∧
        (∀ α β γ : Fin n, A α β γ = A β α γ) ∧
        (∀ (τ : Equiv.Perm (Fin 3)) (v : Fin 3 → Fin n) (δ : Fin n),
          D (v (τ 0)) (v (τ 1)) (v (τ 2)) δ = D (v 0) (v 1) (v 2) δ) := by
  constructor
  · intro hinv
    let c₀ : Fin N → K := fun a ↦ xStar a
    let c₂₀₁ : Fin n → Fin n → Fin N → K := fun α β a ↦
      -polyHess F xStar (s α) (t β) * polyGrad F xStar a - ∑ γ : Fin n, A α β γ * e γ a
    let c₂₀₂ : Fin n → Fin n → Fin N → K := fun α β a ↦
      -polyHess F xStar (s α) (u β) * polyGrad F xStar a - ∑ γ : Fin n, B α β γ * e γ a
    let c₂₁₂ : Fin n → Fin n → Fin N → K := fun α β a ↦
      -polyHess F xStar (t α) (u β) * polyGrad F xStar a - ∑ γ : Fin n, C α β γ * e γ a
    let c₃ : Fin n → Fin n → Fin n → Fin N → K := fun α β γ a ↦
      cubicHessRem F xStar e s t u A B C α β γ * polyGrad F xStar a -
        ∑ δ : Fin n, D α β γ δ * e δ a
    have hcoeff : ∀ a : Fin N,
        (∀ α, DefRing.coeff (defRingBasisIdx10 α) (cubicDefAnsatz F xStar e s t u A B C D a) =
          s α a) ∧
        (∀ α, DefRing.coeff (defRingBasisIdx11 α) (cubicDefAnsatz F xStar e s t u A B C D a) =
          t α a) ∧
        (∀ α, DefRing.coeff (defRingBasisIdx12 α) (cubicDefAnsatz F xStar e s t u A B C D a) =
          u α a) ∧
        (∀ α β, DefRing.coeff (defRingBasisIdx201 α β) (cubicDefAnsatz F xStar e s t u A B C D a) =
          c₂₀₁ α β a) ∧
        (∀ α β, DefRing.coeff (defRingBasisIdx202 α β) (cubicDefAnsatz F xStar e s t u A B C D a) =
          c₂₀₂ α β a) ∧
        (∀ α β, DefRing.coeff (defRingBasisIdx212 α β) (cubicDefAnsatz F xStar e s t u A B C D a) =
          c₂₁₂ α β a) ∧
        (∀ α β γ,
          DefRing.coeff (defRingBasisIdx3 α β γ) (cubicDefAnsatz F xStar e s t u A B C D a) =
            c₃ α β γ a) := fun a ↦ by
      rw [cubicDefAnsatz_eq_defRingThreeElem]
      exact (coeff_defRingThreeElem (c₀ a) (fun α ↦ s α a) (fun α ↦ t α a) (fun α ↦ u α a)
        (fun α β ↦ c₂₀₁ α β a) (fun α β ↦ c₂₀₂ α β a) (fun α β ↦ c₂₁₂ α β a)
        (fun α β γ ↦ c₃ α β γ a)).2
    have hperm_eq : ∀ (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → Option (Fin n)) (a : Fin N),
        DefRing.coeff (f ∘ ⇑σ) (cubicDefAnsatz F xStar e s t u A B C D a) =
          DefRing.coeff f (cubicDefAnsatz F xStar e s t u A B C D a) := fun σ f a ↦ by
      rw [← DefRing.coeff_perm σ f, hinv σ a]
    have hlin_eq : ∀ (w₁ w₂ : Fin n → K),
        (∀ a : Fin N, ∑ γ : Fin n, w₁ γ * e γ a = ∑ γ : Fin n, w₂ γ * e γ a) → w₁ = w₂ := by
      intro w₁ w₂ hw
      have hvec : ∑ γ : Fin n, (w₁ γ - w₂ γ) • e γ = 0 := by
        ext a; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib, hw a, sub_self]
      ext γ
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp he_lin (fun γ ↦ w₁ γ - w₂ γ) hvec γ)
    have hst : s = t := by
      ext α a
      have hp := hperm_eq (Equiv.swap 0 1) (defRingBasisIdx10 α) a
      have hcomp : defRingBasisIdx10 α ∘ ⇑(Equiv.swap (0 : Fin 3) 1) = defRingBasisIdx11 α := by
        ext i; fin_cases i <;> rfl
      rw [hcomp, (hcoeff a).2.1 α, (hcoeff a).1 α] at hp; exact hp.symm
    have htu : t = u := by
      ext α a
      have hp := hperm_eq (Equiv.swap 1 2) (defRingBasisIdx11 α) a
      have hcomp : defRingBasisIdx11 α ∘ ⇑(Equiv.swap (1 : Fin 3) 2) = defRingBasisIdx12 α := by
        ext i; fin_cases i <;> rfl
      rw [hcomp, (hcoeff a).2.2.1 α, (hcoeff a).2.1 α] at hp; exact hp.symm
    subst hst; subst htu
    have hAB : A = B := by
      ext α β γ
      have h2 := hlin_eq (A α β) (B α β) fun a ↦ by
        have hp := hperm_eq (Equiv.swap 1 2) (defRingBasisIdx201 α β) a
        have hcomp : defRingBasisIdx201 α β ∘ ⇑(Equiv.swap (1 : Fin 3) 2) =
            defRingBasisIdx202 α β := by
          ext i; fin_cases i <;> rfl
        rw [hcomp, (hcoeff a).2.2.2.2.1 α β, (hcoeff a).2.2.2.1 α β] at hp
        dsimp only [c₂₀₂, c₂₀₁] at hp; linear_combination hp
      exact congrFun h2 γ
    have hBC : B = C := by
      ext α β γ
      have h2 := hlin_eq (B α β) (C α β) fun a ↦ by
        have hp := hperm_eq (Equiv.swap 0 1) (defRingBasisIdx202 α β) a
        have hcomp : defRingBasisIdx202 α β ∘ ⇑(Equiv.swap (0 : Fin 3) 1) =
            defRingBasisIdx212 α β := by
          ext i; fin_cases i <;> rfl
        rw [hcomp, (hcoeff a).2.2.2.2.2.1 α β, (hcoeff a).2.2.2.2.1 α β] at hp
        dsimp only [c₂₁₂, c₂₀₂] at hp; linear_combination hp
      exact congrFun h2 γ
    subst hAB; subst hBC
    have hAsymm : ∀ α β γ : Fin n, A α β γ = A β α γ := fun α β γ ↦
      congrFun (hlin_eq (A α β) (A β α) fun a ↦ by
        have hp := hperm_eq (Equiv.swap 0 1) (defRingBasisIdx201 α β) a
        have hcomp : defRingBasisIdx201 α β ∘ ⇑(Equiv.swap (0 : Fin 3) 1) =
            defRingBasisIdx201 β α := by
          ext i; fin_cases i <;> rfl
        rw [hcomp, (hcoeff a).2.2.2.1 β α, (hcoeff a).2.2.2.1 α β] at hp
        dsimp only [c₂₀₁] at hp; rw [polyHess_symm F xStar (s β) (s α)] at hp
        linear_combination hp) γ
    have hD12 : ∀ α β γ δ : Fin n, D α β γ δ = D β α γ δ := fun α β γ δ ↦
      congrFun (hlin_eq (D α β γ) (D β α γ) fun a ↦ by
        have hp := hperm_eq (Equiv.swap 0 1) (defRingBasisIdx3 α β γ) a
        have hcomp : defRingBasisIdx3 α β γ ∘ ⇑(Equiv.swap (0 : Fin 3) 1) =
            defRingBasisIdx3 β α γ := by
          ext i; fin_cases i <;> rfl
        rw [hcomp, (hcoeff a).2.2.2.2.2.2 β α γ, (hcoeff a).2.2.2.2.2.2 α β γ] at hp
        dsimp only [c₃] at hp
        rw [cubicHessRem_def, cubicHessRem_def] at hp
        have htd : polyThirdDeriv F xStar (s β) (s α) (s γ) =
            polyThirdDeriv F xStar (s α) (s β) (s γ) :=
          polyThirdDerivAlg_swap_12 F xStar (s β) (s α) (s γ)
        have hAeq : (∑ δ' : Fin n, A β α δ' * polyHess F xStar (s γ) (e δ')) =
            ∑ δ' : Fin n, A α β δ' * polyHess F xStar (s γ) (e δ') :=
          Finset.sum_congr rfl fun δ' _ ↦ by rw [hAsymm β α δ']
        rw [htd, polyHess_symm F xStar (s β) (s α), hAeq] at hp
        linear_combination hp) δ
    have hD23 : ∀ α β γ δ : Fin n, D α β γ δ = D α γ β δ := fun α β γ δ ↦
      congrFun (hlin_eq (D α β γ) (D α γ β) fun a ↦ by
        have hp := hperm_eq (Equiv.swap 1 2) (defRingBasisIdx3 α β γ) a
        have hcomp : defRingBasisIdx3 α β γ ∘ ⇑(Equiv.swap (1 : Fin 3) 2) =
            defRingBasisIdx3 α γ β := by
          ext i; fin_cases i <;> rfl
        rw [hcomp, (hcoeff a).2.2.2.2.2.2 α γ β, (hcoeff a).2.2.2.2.2.2 α β γ] at hp
        dsimp only [c₃] at hp
        rw [cubicHessRem_def, cubicHessRem_def] at hp
        have htd : polyThirdDeriv F xStar (s α) (s γ) (s β) =
            polyThirdDeriv F xStar (s α) (s β) (s γ) :=
          polyThirdDerivAlg_swap_23 F xStar (s α) (s γ) (s β)
        have hAeq : (∑ δ' : Fin n, A γ β δ' * polyHess F xStar (s α) (e δ')) =
            ∑ δ' : Fin n, A β γ δ' * polyHess F xStar (s α) (e δ') :=
          Finset.sum_congr rfl fun δ' _ ↦ by rw [hAsymm γ β δ']
        rw [htd, polyHess_symm F xStar (s γ) (s β), hAeq] at hp
        linear_combination hp) δ
    exact ⟨rfl, rfl, rfl, rfl, hAsymm, fun τ v δ ↦
      perm_fin3_symm_of_swaps (fun a b c ↦ D a b c δ)
        (fun a b c ↦ hD12 a b c δ) (fun a b c ↦ hD23 a b c δ) τ v⟩
  · rintro ⟨rfl, rfl, rfl, rfl, hAsymm, hDsymm⟩ σ a
    rw [cubicDefAnsatz_symm_eq_symmEmbed F xStar e s A D hAsymm hDsymm a]
    exact DefRing.perm_symmEmbed σ _

/-- Completeness of the general third-order perturbative chart ansatz `cubicPertGeneralAnsatz`:
when `e` is a basis of $T_{x_\star} X$ over $K$ (linearly independent and spanning), every
pointed solution $q : \mathrm{Fin}\, N \to \mathrm{Pert}_{n,3}(\lambda)$ of $F(q) = 0$ with
augmentation $x_\star$ has the form `cubicPertGeneralAnsatz F xStar e s A B` for some
$s \in T_{x_\star} X$, symmetric $A_{\alpha\beta}^\gamma = A_{\beta\alpha}^\gamma$, and
$\mathrm{S}_3$-symmetric $B_{\alpha\beta\gamma}^\delta$. -/
theorem exists_cubicPertGeneralAnsatz_eq_of_aeval_eq_zero {N n : ℕ} {K : Type*} [CommRing K]
    [Algebra ℚ K] (F : MvPolynomial (Fin N) K) (xStar : Fin N → K)
    (hgrad : dotProd (polyGrad F xStar) (polyGrad F xStar) = 1)
    (e : Fin n → Fin N → K)
    (he_lin : LinearIndependent K e)
    (he_span : Submodule.span K (Set.range e) = tangentSubmodule F xStar)
    (q : Fin N → PertRing n 3 K)
    (hq_sol : MvPolynomial.aeval q F = 0)
    (hq_aug : ∀ a : Fin N, PertRing.aug (q a) = xStar a) :
    ∃ (s : Fin n → Fin N → K) (A : Fin n → Fin n → Fin n → K)
      (B : Fin n → Fin n → Fin n → Fin n → K),
      (∀ α : Fin n, dotProd (polyGrad F xStar) (s α) = 0) ∧
      (∀ α β γ : Fin n, A α β γ = A β α γ) ∧
      (∀ (τ : Equiv.Perm (Fin 3)) (v : Fin 3 → Fin n) (δ : Fin n),
        B (v (τ 0)) (v (τ 1)) (v (τ 2)) δ = B (v 0) (v 1) (v 2) δ) ∧
      q = cubicPertGeneralAnsatz F xStar e s A B := by
  let p : Fin N → DefRing n 3 K := fun a ↦ DefRing.symmEmbed n 3 K (q a)
  have hp_sol : MvPolynomial.aeval p F = 0 := by
    change MvPolynomial.aeval (fun a ↦ DefRing.symmEmbed n 3 K (q a)) F = 0
    rw [← MvPolynomial.comp_aeval_apply, hq_sol, map_zero]
  have hp_aug : ∀ a : Fin N, DefRing.aug (p a) = xStar a := fun a ↦ by
    dsimp only [p]; rw [← AlgHom.comp_apply, DefRing.aug_comp_symmEmbed, hq_aug a]
  obtain ⟨s, t, u, A, B, C, D, hs, _, _, hp_eq⟩ :=
    exists_cubicDefAnsatz_eq_of_aeval_eq_zero F xStar hgrad e he_span p hp_sol hp_aug
  have hinv : ∀ (σ : Equiv.Perm (Fin 3)) (a : Fin N),
      σ • cubicDefAnsatz F xStar e s t u A B C D a =
        cubicDefAnsatz F xStar e s t u A B C D a := fun σ a ↦ by
    rw [← congrFun hp_eq a]; exact DefRing.perm_symmEmbed σ (q a)
  obtain ⟨rfl, rfl, rfl, rfl, hAsymm, hDsymm⟩ :=
    (cubicDefAnsatz_isInvariant_iff F xStar e s t u he_lin A B C D).mp hinv
  refine ⟨s, A, D, hs, hAsymm, hDsymm, ?_⟩
  ext a; apply DefRing.symmEmbed_injective n 3 K
  rw [← cubicDefAnsatz_symm_eq_symmEmbed F xStar e s A D hAsymm hDsymm a]
  exact congrFun hp_eq a

/-- Completeness of the third-order perturbative chart ansatz `cubicPertAnsatz` for a quadric
hypersurface $F = 0$ ($\deg F \le 2$) over $\mathrm{Pert}_{n,3}(\lambda)$: every pointed
solution $q$ has the form `cubicPertAnsatz F xStar e s A B` with symmetric $A_{\alpha\beta}^\gamma$
and $\mathrm{S}_3$-symmetric $B_{\alpha\beta\gamma}^\delta$. -/
theorem exists_cubicPertAnsatz_eq_of_aeval_eq_zero {N n : ℕ} {K : Type*} [CommRing K]
    [Algebra ℚ K] (F : MvPolynomial (Fin N) K) (hF : F.totalDegree ≤ 2) (xStar : Fin N → K)
    (hgrad : dotProd (polyGrad F xStar) (polyGrad F xStar) = 1)
    (e : Fin n → Fin N → K)
    (he_lin : LinearIndependent K e)
    (he_span : Submodule.span K (Set.range e) = tangentSubmodule F xStar)
    (q : Fin N → PertRing n 3 K)
    (hq_sol : MvPolynomial.aeval q F = 0)
    (hq_aug : ∀ a : Fin N, PertRing.aug (q a) = xStar a) :
    ∃ (s : Fin n → Fin N → K) (A : Fin n → Fin n → Fin n → K)
      (B : Fin n → Fin n → Fin n → Fin n → K),
      (∀ α : Fin n, dotProd (polyGrad F xStar) (s α) = 0) ∧
      (∀ α β γ : Fin n, A α β γ = A β α γ) ∧
      (∀ (τ : Equiv.Perm (Fin 3)) (v : Fin 3 → Fin n) (δ : Fin n),
        B (v (τ 0)) (v (τ 1)) (v (τ 2)) δ = B (v 0) (v 1) (v 2) δ) ∧
      q = cubicPertAnsatz F xStar e s A B := by
  obtain ⟨s, A, B, hs, hA, hB, hq⟩ :=
    exists_cubicPertGeneralAnsatz_eq_of_aeval_eq_zero F xStar hgrad e he_lin he_span q
      hq_sol hq_aug
  exact ⟨s, A, B, hs, hA, hB, hq.trans (cubicPertGeneralAnsatz_eq_of_totalDegree_le_two F hF ..)⟩

/-! ### Section 2: Concrete Smooth Quadric Benchmark ($S^2 \subset \mathbb{Q}^3$) -/

/-- Normalized defining polynomial $F(x) = \frac{1}{2}((x^0)^2 + (x^1)^2 + (x^2)^2 - 1)$ of
the unit $2$-sphere $S^2 \subset \mathbb{Q}^3$. -/
def spherePoly : MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.C (1 / 2 : ℚ) *
    (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 - 1)

/-- Smooth base point $x_\star = (1, 0, 0) \in S^2(\mathbb{Q})$. -/
def sphereBasePoint : Fin 3 → ℚ := ![1, 0, 0]

/-- Orthonormal tangent basis $e_0 = (0, 1, 0)$, $e_1 = (0, 0, 1)$ of $T_{x_\star} S^2$. -/
def sphereTangentBasis : Fin 2 → Fin 3 → ℚ := ![ ![0, 1, 0], ![0, 0, 1] ]

/-- `spherePoly` is a quadratic polynomial (`totalDegree ≤ 2`). -/
theorem spherePoly_totalDegree : spherePoly.totalDegree ≤ 2 := by
  classical
  have hC : (MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial (Fin 3) ℚ).totalDegree ≤ 0 :=
    (MvPolynomial.totalDegree_C _).le
  have hx0 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 3) ℚ).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_X_pow 0 2).le
  have hx1 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) ℚ).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_X_pow 1 2).le
  have hx2 : (MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 3) ℚ).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_X_pow 2 2).le
  have h1 : (1 : MvPolynomial (Fin 3) ℚ).totalDegree ≤ 0 := by simp
  have hsum : (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 - 1 :
      MvPolynomial (Fin 3) ℚ).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le hx0 hx1)) hx2))
      (h1.trans (by omega)))
  exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

/-- `sphereBasePoint` lies on the unit $2$-sphere (`spherePoly xStar = 0`). -/
theorem eval_sphereBasePoint : MvPolynomial.eval sphereBasePoint spherePoly = 0 := by
  simp [spherePoly, sphereBasePoint]

/-- Gradient of `spherePoly` at `sphereBasePoint` is $(1, 0, 0)$. -/
theorem polyGrad_sphereBasePoint : polyGrad spherePoly sphereBasePoint = ![1, 0, 0] := by
  ext i
  rw [polyGrad_apply]
  fin_cases i <;> simp [spherePoly, sphereBasePoint, MvPolynomial.pderiv_X]

/-- Smoothness normalization $\langle \partial F(x_\star), \partial F(x_\star) \rangle = 1$ at
`sphereBasePoint`. -/
theorem dotProd_polyGrad_sphereBasePoint :
    dotProd (polyGrad spherePoly sphereBasePoint) (polyGrad spherePoly sphereBasePoint) = 1 := by
  rw [polyGrad_sphereBasePoint, dotProd_def]; simp [Fin.sum_univ_three]

/-- `sphereTangentBasis` vectors are orthogonal to $\partial F(x_\star)$. -/
theorem sphereTangentBasis_orthog (γ : Fin 2) :
    dotProd (polyGrad spherePoly sphereBasePoint) (sphereTangentBasis γ) = 0 := by
  rw [polyGrad_sphereBasePoint, dotProd_def]
  fin_cases γ <;> simp [sphereTangentBasis, Fin.sum_univ_three]

/-- `sphereTangentBasis` is $\mathbb{Q}$-linearly independent. -/
theorem sphereTangentBasis_linearIndependent : LinearIndependent ℚ sphereTangentBasis := by
  rw [Fintype.linearIndependent_iff]; intro c hc γ
  have h1 := congrFun hc 1; have h2 := congrFun hc 2
  simp [sphereTangentBasis] at h1 h2
  fin_cases γ <;> assumption

/-- `sphereTangentBasis` spans $T_{x_\star} S^2$. -/
theorem sphereTangentBasis_span :
    Submodule.span ℚ (Set.range sphereTangentBasis) =
      tangentSubmodule spherePoly sphereBasePoint := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro v ⟨γ, rfl⟩; exact sphereTangentBasis_orthog γ
  · intro v hv
    have hv0 : v 0 = 0 := by
      rw [mem_tangentSubmodule_iff, polyGrad_sphereBasePoint, dotProd_def,
        Fin.sum_univ_three] at hv
      simpa using hv
    have hv_eq : v = v 1 • sphereTangentBasis 0 + v 2 • sphereTangentBasis 1 := by
      ext i; fin_cases i <;> simp [sphereTangentBasis, hv0]
    rw [hv_eq]
    exact add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- Third-order perturbative chart ansatz on $S^2$ around $x_\star = (1, 0, 0)$ vanishes
identically on $S^2$ in $\mathrm{Pert}_{2,3}(\lambda)$. -/
theorem sphere_cubicPertAnsatz_aeval_eq_zero
    (A : Fin 2 → Fin 2 → Fin 2 → ℚ) (B : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℚ) :
    MvPolynomial.aeval
      (cubicPertAnsatz spherePoly sphereBasePoint sphereTangentBasis sphereTangentBasis A B)
      spherePoly = 0 :=
  aeval_cubicPertAnsatz_eq_zero spherePoly spherePoly_totalDegree sphereBasePoint
    eval_sphereBasePoint dotProd_polyGrad_sphereBasePoint sphereTangentBasis sphereTangentBasis
    sphereTangentBasis_orthog sphereTangentBasis_orthog A B

/-- Symmetric third-order deformational chart ansatz on $S^2$ around $x_\star = (1, 0, 0)$ is
both a solution of $F = 0$ in $\mathrm{Def}_{2,3}(\epsilon)$ and $\mathrm{S}_3$-invariant. -/
theorem sphere_cubicDefAnsatz_invariant_and_sol
    (A : Fin 2 → Fin 2 → Fin 2 → ℚ) (D : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℚ)
    (hA : ∀ α β γ : Fin 2, A α β γ = A β α γ)
    (hD : ∀ (τ : Equiv.Perm (Fin 3)) (v : Fin 3 → Fin 2) (δ : Fin 2),
      D (v (τ 0)) (v (τ 1)) (v (τ 2)) δ = D (v 0) (v 1) (v 2) δ) :
    MvPolynomial.aeval
      (cubicDefAnsatz spherePoly sphereBasePoint sphereTangentBasis
        sphereTangentBasis sphereTangentBasis sphereTangentBasis A A A D) spherePoly = 0 ∧
      ∀ (σ : Equiv.Perm (Fin 3)) (a : Fin 3),
        σ • cubicDefAnsatz spherePoly sphereBasePoint sphereTangentBasis
          sphereTangentBasis sphereTangentBasis sphereTangentBasis A A A D a =
          cubicDefAnsatz spherePoly sphereBasePoint sphereTangentBasis
            sphereTangentBasis sphereTangentBasis sphereTangentBasis A A A D a := by
  refine ⟨aeval_cubicDefAnsatz_eq_zero spherePoly sphereBasePoint eval_sphereBasePoint
    dotProd_polyGrad_sphereBasePoint sphereTangentBasis sphereTangentBasis sphereTangentBasis
    sphereTangentBasis sphereTangentBasis_orthog sphereTangentBasis_orthog
    sphereTangentBasis_orthog sphereTangentBasis_orthog A A A D, ?_⟩
  exact (cubicDefAnsatz_isInvariant_iff spherePoly sphereBasePoint sphereTangentBasis
    sphereTangentBasis sphereTangentBasis sphereTangentBasis sphereTangentBasis_linearIndependent
    A A A D).mpr ⟨rfl, rfl, rfl, rfl, hA, hD⟩

end Papers.arxiv_2504_12479

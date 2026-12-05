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

public import Papers.arxiv_2504_12479.CubicDeformationalCharts

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cubic Perturbative Ansätze and Statement 2.1 Symmetrization (`arXiv:2504.12479v1`)

This module formalizes the third-order perturbative chart ansätze `cubicPertAnsatz` and
`cubicPertGeneralAnsatz`, the symmetrization identities of Statement 2.1 in
$\mathrm{Def}_{n,3}(\epsilon)$, the realization of symmetric deformational charts as
$\mathcal{I}_{\mathrm{S}}$-images of perturbative charts, and the soundness of
`cubicPertGeneralAnsatz` and `cubicPertAnsatz` over $\mathrm{Pert}_{n,3}(\lambda)$.

## Main declarations

- **Perturbative chart ansätze**: `cubicPertAnsatz`, `cubicPertGeneralAnsatz`,
  `cubicPertGeneralAnsatz_eq_of_totalDegree_le_two`, `aug_cubicPertAnsatz`,
  `aug_cubicPertGeneralAnsatz`.
- **Statement 2.1 symmetrization identities**: `sigmaEps`, `symmEmbed_lam_eq_sigmaEps`,
  `quadric_symm_pair_identity`, `quadric_symm_triple_identity`.
- **Symmetrized deformational chart & soundness**: `cubicDefSymmAnsatz`,
  `cubicDefSymmAnsatz_eq_symmEmbed`, `cubicDefAnsatz_symm_eq_cubicDefSymmAnsatz`,
  `cubicDefAnsatz_symm_eq_symmEmbed`, `cubicDefAnsatz_symm_eq_symmEmbed_of_totalDegree_le_two`,
  `aeval_cubicPertGeneralAnsatz_eq_zero`, `aeval_cubicPertAnsatz_eq_zero`.

## Source correspondence

- `main.tex` (`arXiv:2504.12479v1`): Section 2.2 (lines 175–183
  and 195–214), including eq. (178) (`cubicPertAnsatz`), Statement 2.1 eqs. (198) & (202), and
  eq. (210) (`cubicDefSymmAnsatz`).

## Formalization Notes

- None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_12479

/-! ### Section 1: Third-Order Perturbative Chart Ansätze -/

/-- Third-order perturbative chart ansatz for a quadric hypersurface $F = 0$ around $x_\star$
over $\mathrm{Pert}_{n,3}(\lambda)$. -/
def cubicPertAnsatz {N n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (e s : Fin n → Fin N → K)
    (A : Fin n → Fin n → Fin n → K) (B : Fin n → Fin n → Fin n → Fin n → K)
    (a : Fin N) : PertRing n 3 K :=
  algebraMap K (PertRing n 3 K) (xStar a) +
    ∑ α : Fin n, PertRing.lam α * algebraMap K (PertRing n 3 K) (s α a) -
    ∑ α : Fin n, ∑ β : Fin n, PertRing.lam α * PertRing.lam β *
      algebraMap K (PertRing n 3 K)
        (algebraMap ℚ K (1 / 2 : ℚ) * polyHess F xStar (s α) (s β) * polyGrad F xStar a) -
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, PertRing.lam α * PertRing.lam β *
      algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 2 : ℚ) * A α β γ * e γ a) +
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      PertRing.lam α * PertRing.lam β * PertRing.lam γ *
        algebraMap K (PertRing n 3 K)
          (algebraMap ℚ K (1 / 2 : ℚ) * polyHess F xStar (s α) (polyGrad F xStar) *
            polyHess F xStar (s β) (s γ) * polyGrad F xStar a) -
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      PertRing.lam α * PertRing.lam β * PertRing.lam γ *
        algebraMap K (PertRing n 3 K)
          (algebraMap ℚ K (1 / 6 : ℚ) *
            (∑ δ : Fin n, B α β γ δ * e δ a -
              3 * ∑ δ : Fin n,
                A α β δ * polyHess F xStar (s γ) (e δ) * polyGrad F xStar a))

/-- General third-order perturbative chart ansatz for an arbitrary hypersurface $F = 0$
around $x_\star$ over $\mathrm{Pert}_{n,3}(\lambda)$, including the cubic derivative term
$-\frac{1}{6} \lambda^\alpha \lambda^\beta \lambda^\gamma
\partial^3 F(x_\star)(s_\alpha, s_\beta, s_\gamma) \partial F(x_\star)$. -/
def cubicPertGeneralAnsatz {N n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (e s : Fin n → Fin N → K)
    (A : Fin n → Fin n → Fin n → K) (B : Fin n → Fin n → Fin n → Fin n → K)
    (a : Fin N) : PertRing n 3 K :=
  cubicPertAnsatz F xStar e s A B a -
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      PertRing.lam α * PertRing.lam β * PertRing.lam γ *
        algebraMap K (PertRing n 3 K)
          (algebraMap ℚ K (1 / 6 : ℚ) * polyThirdDeriv F xStar (s α) (s β) (s γ) *
            polyGrad F xStar a)

/-- For quadrics (`F.totalDegree ≤ 2`), `cubicPertGeneralAnsatz` reduces to `cubicPertAnsatz`. -/
theorem cubicPertGeneralAnsatz_eq_of_totalDegree_le_two {N n : ℕ} {K : Type*} [CommRing K]
    [Algebra ℚ K] (F : MvPolynomial (Fin N) K) (hF : F.totalDegree ≤ 2)
    (xStar : Fin N → K) (e s : Fin n → Fin N → K)
    (A : Fin n → Fin n → Fin n → K) (B : Fin n → Fin n → Fin n → Fin n → K) :
    cubicPertGeneralAnsatz F xStar e s A B = cubicPertAnsatz F xStar e s A B := by
  ext a
  simp [cubicPertGeneralAnsatz, polyThirdDeriv_eq_zero_of_totalDegree_le_two F hF]

@[simp]
theorem aug_cubicPertAnsatz {N n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (e s : Fin n → Fin N → K)
    (A : Fin n → Fin n → Fin n → K) (B : Fin n → Fin n → Fin n → Fin n → K) (a : Fin N) :
    PertRing.aug (cubicPertAnsatz F xStar e s A B a) = xStar a := by
  simp [cubicPertAnsatz]

@[simp]
theorem aug_cubicPertGeneralAnsatz {N n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (e s : Fin n → Fin N → K)
    (A : Fin n → Fin n → Fin n → K) (B : Fin n → Fin n → Fin n → Fin n → K) (a : Fin N) :
    PertRing.aug (cubicPertGeneralAnsatz F xStar e s A B a) = xStar a := by
  simp [cubicPertGeneralAnsatz]

/-! ### Section 2: Statement 2.1 Symmetrization Identities -/

/-- Sum of the three deformation generators $\Sigma\epsilon^\alpha = \epsilon_0^\alpha +
\epsilon_1^\alpha + \epsilon_2^\alpha$ in $\mathrm{Def}_{n,3}(\epsilon)$. -/
def sigmaEps {n : ℕ} {K : Type*} [CommRing K] (α : Fin n) : DefRing n 3 K :=
  DefRing.eps 0 α + DefRing.eps 1 α + DefRing.eps 2 α

/-- The canonical symmetrization embedding sends $\lambda^\alpha$ to $\Sigma\epsilon^\alpha$. -/
theorem symmEmbed_lam_eq_sigmaEps {n : ℕ} {K : Type*} [CommRing K] (α : Fin n) :
    DefRing.symmEmbed n 3 K (PertRing.lam α) = sigmaEps α := by
  rw [DefRing.symmEmbed_lam, Fin.sum_univ_three, sigmaEps, add_assoc]

private theorem sigmaEps_mul_sigmaEps {n : ℕ} {K : Type*} [CommRing K] (α β : Fin n) :
    sigmaEps α * sigmaEps β =
      (DefRing.eps 0 α * DefRing.eps 1 β + DefRing.eps 1 α * DefRing.eps 0 β +
       DefRing.eps 0 α * DefRing.eps 2 β + DefRing.eps 2 α * DefRing.eps 0 β +
       DefRing.eps 1 α * DefRing.eps 2 β + DefRing.eps 2 α * DefRing.eps 1 β : DefRing n 3 K) := by
  calc sigmaEps α * sigmaEps β
      = (DefRing.eps 0 α * DefRing.eps 0 β + DefRing.eps 1 α * DefRing.eps 1 β +
          DefRing.eps 2 α * DefRing.eps 2 β) +
        (DefRing.eps 0 α * DefRing.eps 1 β + DefRing.eps 1 α * DefRing.eps 0 β +
          DefRing.eps 0 α * DefRing.eps 2 β + DefRing.eps 2 α * DefRing.eps 0 β +
          DefRing.eps 1 α * DefRing.eps 2 β + DefRing.eps 2 α * DefRing.eps 1 β) := by
        dsimp only [sigmaEps]; ring
    _ = _ := by simp [DefRing.eps_mul_eps]

private theorem sigmaEps_mul_sigmaEps_mul_sigmaEps {n : ℕ} {K : Type*} [CommRing K]
    (α β γ : Fin n) :
    sigmaEps α * sigmaEps β * sigmaEps γ =
      (DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ +
       DefRing.eps 0 α * DefRing.eps 2 β * DefRing.eps 1 γ +
       DefRing.eps 1 α * DefRing.eps 0 β * DefRing.eps 2 γ +
       DefRing.eps 1 α * DefRing.eps 2 β * DefRing.eps 0 γ +
       DefRing.eps 2 α * DefRing.eps 0 β * DefRing.eps 1 γ +
       DefRing.eps 2 α * DefRing.eps 1 β * DefRing.eps 0 γ : DefRing n 3 K) := by
  have hkill : ∀ (i j : Fin 3) (a b c : Fin n),
      (DefRing.eps i a * DefRing.eps j b : DefRing n 3 K) * (DefRing.eps i c + DefRing.eps j c) =
        0 := fun i j a b c ↦ by
    calc (DefRing.eps i a * DefRing.eps j b : DefRing n 3 K) * (DefRing.eps i c + DefRing.eps j c)
        = (DefRing.eps i a * DefRing.eps i c) * DefRing.eps j b +
          DefRing.eps i a * (DefRing.eps j b * DefRing.eps j c) := by ring
      _ = 0 := by simp [DefRing.eps_mul_eps]
  have h1 : ∀ (i j k : Fin 3),
      sigmaEps γ = DefRing.eps i γ + DefRing.eps j γ + DefRing.eps k γ →
      (DefRing.eps i α * DefRing.eps j β : DefRing n 3 K) * sigmaEps γ =
        (DefRing.eps i α * DefRing.eps j β) * (DefRing.eps i γ + DefRing.eps j γ) +
          DefRing.eps i α * DefRing.eps j β * DefRing.eps k γ := fun i j k hσ ↦ by
    rw [hσ]; ring
  rw [sigmaEps_mul_sigmaEps]
  simp only [add_mul]
  rw [h1 0 1 2 rfl, h1 1 0 2 (by dsimp only [sigmaEps]; abel),
    h1 0 2 1 (by dsimp only [sigmaEps]; abel), h1 2 0 1 (by dsimp only [sigmaEps]; abel),
    h1 1 2 0 (by dsimp only [sigmaEps]; abel), h1 2 1 0 (by dsimp only [sigmaEps]; abel),
    hkill 0 1, hkill 1 0, hkill 0 2, hkill 2 0, hkill 1 2, hkill 2 1]
  abel

private theorem sum3_cycle {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin n → Fin n → Fin n → M) :
    (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, f α β γ) =
      ∑ γ : Fin n, ∑ α : Fin n, ∑ β : Fin n, f α β γ :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private theorem sum4_cycle_last {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin n → Fin n → Fin n → Fin n → M) :
    (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n, f α β γ δ) =
      ∑ δ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, f α β γ δ :=
  (Finset.sum_congr rfl fun _ _ ↦ sum3_cycle _).trans Finset.sum_comm

private theorem sum4_swap_pairs {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin n → Fin n → Fin n → Fin n → M) :
    (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n, f α β γ δ) =
      ∑ γ : Fin n, ∑ δ : Fin n, ∑ α : Fin n, ∑ β : Fin n, f α β γ δ :=
  ((sum4_cycle_last f).trans (Finset.sum_congr rfl fun _ _ ↦ sum3_cycle _)).trans Finset.sum_comm

/-- First symmetrization identity in $\mathrm{Def}_{n,3}(\epsilon)$ for symmetric $2$-tensors
$U_{\alpha\beta} = U_{\beta\alpha}$. -/
theorem quadric_symm_pair_identity {n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (U : Fin n → Fin n → K) (hU : ∀ α β : Fin n, U α β = U β α) :
    ∑ α : Fin n, ∑ β : Fin n,
      (DefRing.eps 0 α * DefRing.eps 1 β + DefRing.eps 0 α * DefRing.eps 2 β +
        DefRing.eps 1 α * DefRing.eps 2 β) * algebraMap K (DefRing n 3 K) (U α β) =
    ∑ α : Fin n, ∑ β : Fin n,
      algebraMap K (DefRing n 3 K) (U α β) *
        (sigmaEps α * sigmaEps β *
          algebraMap K (DefRing n 3 K) (algebraMap ℚ K (1 / 2 : ℚ))) := by
  let R := DefRing n 3 K
  have h2 : (2 : K) * algebraMap ℚ K (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul, show (2 : ℚ) * (1 / 2 : ℚ) = 1 by norm_num,
      map_one]
  let S01 : R := ∑ α : Fin n, ∑ β : Fin n,
    DefRing.eps 0 α * DefRing.eps 1 β * algebraMap K R (U α β)
  let S02 : R := ∑ α : Fin n, ∑ β : Fin n,
    DefRing.eps 0 α * DefRing.eps 2 β * algebraMap K R (U α β)
  let S12 : R := ∑ α : Fin n, ∑ β : Fin n,
    DefRing.eps 1 α * DefRing.eps 2 β * algebraMap K R (U α β)
  have hswap : ∀ i j : Fin 3,
      (∑ α : Fin n, ∑ β : Fin n, DefRing.eps i α * DefRing.eps j β * algebraMap K R (U α β)) =
      ∑ α : Fin n, ∑ β : Fin n, DefRing.eps j α * DefRing.eps i β * algebraMap K R (U α β) :=
    fun i j ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
        rw [hU β α]; ring
  have hL : (∑ α : Fin n, ∑ β : Fin n,
      (DefRing.eps 0 α * DefRing.eps 1 β + DefRing.eps 0 α * DefRing.eps 2 β +
        DefRing.eps 1 α * DefRing.eps 2 β) * algebraMap K R (U α β)) = S01 + S02 + S12 := by
    simp only [add_mul, Finset.sum_add_distrib, S01, S02, S12]
  have hR : (∑ α : Fin n, ∑ β : Fin n,
      algebraMap K R (U α β) *
        (sigmaEps α * sigmaEps β * algebraMap K R (algebraMap ℚ K (1 / 2 : ℚ)))) =
      algebraMap K R (algebraMap ℚ K (1 / 2 : ℚ)) * (2 * (S01 + S02 + S12)) := by
    simp_rw [sigmaEps_mul_sigmaEps]
    have hexp : ∀ α β : Fin n,
        algebraMap K R (U α β) *
          ((DefRing.eps 0 α * DefRing.eps 1 β + DefRing.eps 1 α * DefRing.eps 0 β +
            DefRing.eps 0 α * DefRing.eps 2 β + DefRing.eps 2 α * DefRing.eps 0 β +
            DefRing.eps 1 α * DefRing.eps 2 β + DefRing.eps 2 α * DefRing.eps 1 β) *
            algebraMap K R (algebraMap ℚ K (1 / 2 : ℚ))) =
        algebraMap K R (algebraMap ℚ K (1 / 2 : ℚ)) *
          (DefRing.eps 0 α * DefRing.eps 1 β * algebraMap K R (U α β) +
           DefRing.eps 1 α * DefRing.eps 0 β * algebraMap K R (U α β) +
           DefRing.eps 0 α * DefRing.eps 2 β * algebraMap K R (U α β) +
           DefRing.eps 2 α * DefRing.eps 0 β * algebraMap K R (U α β) +
           DefRing.eps 1 α * DefRing.eps 2 β * algebraMap K R (U α β) +
           DefRing.eps 2 α * DefRing.eps 1 β * algebraMap K R (U α β)) := fun α β ↦ by ring
    simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib]
    change algebraMap K R (algebraMap ℚ K (1 / 2 : ℚ)) * (S01 + _ + S02 + _ + S12 + _) = _
    rw [← hswap 0 1, ← hswap 0 2, ← hswap 1 2]; ring
  rw [hL, hR]
  calc S01 + S02 + S12 = algebraMap K R ((2 : K) * algebraMap ℚ K (1 / 2 : ℚ)) *
        (S01 + S02 + S12) := by rw [h2, map_one, one_mul]
    _ = algebraMap K R (algebraMap ℚ K (1 / 2 : ℚ)) * (2 * (S01 + S02 + S12)) := by
      simp only [map_mul, map_ofNat]; ring

/-- Second symmetrization identity in $\mathrm{Def}_{n,3}(\epsilon)$ for $\mathrm{S}_3$-symmetric
$3$-tensors $V_{\alpha\beta\gamma}$. -/
theorem quadric_symm_triple_identity {n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (V : Fin n → Fin n → Fin n → K)
    (hV : ∀ (τ : Equiv.Perm (Fin 3)) (v : Fin 3 → Fin n),
      V (v (τ 0)) (v (τ 1)) (v (τ 2)) = V (v 0) (v 1) (v 2)) :
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
        algebraMap K (DefRing n 3 K) (V α β γ) =
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      algebraMap K (DefRing n 3 K) (V α β γ) *
        (sigmaEps α * sigmaEps β * sigmaEps γ *
          algebraMap K (DefRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ))) := by
  let R := DefRing n 3 K
  have h6 : (6 : K) * algebraMap ℚ K (1 / 6 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 6, ← map_mul, show (6 : ℚ) * (1 / 6 : ℚ) = 1 by norm_num,
      map_one]
  have hp : ∀ (τ : Equiv.Perm (Fin 3)) (α β γ a b c : Fin n),
      V (![α, β, γ] (τ 0)) (![α, β, γ] (τ 1)) (![α, β, γ] (τ 2)) = V a b c →
      V a b c = V α β γ := fun τ α β γ a b c h ↦ h.symm.trans (hV τ ![α, β, γ])
  let S : R := ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
    DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ * algebraMap K R (V α β γ)
  have h021 : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps 0 α * DefRing.eps 2 β * DefRing.eps 1 γ * algebraMap K R (V α β γ)) = S := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ by
      rw [hp (Equiv.swap 1 2) α β γ α γ β rfl]; ring
  have h102 : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps 1 α * DefRing.eps 0 β * DefRing.eps 2 γ * algebraMap K R (V α β γ)) = S := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun γ _ ↦ by rw [hp (Equiv.swap 0 1) α β γ β α γ rfl]; ring
  have h120 : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps 1 α * DefRing.eps 2 β * DefRing.eps 0 γ * algebraMap K R (V α β γ)) = S := by
    rw [sum3_cycle (fun α β γ ↦
      DefRing.eps 1 α * DefRing.eps 2 β * DefRing.eps 0 γ * algebraMap K R (V α β γ))]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun γ _ ↦ by
        rw [hp (Equiv.swap 0 1 * Equiv.swap 1 2) α β γ β γ α rfl]; ring
  have h201 : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps 2 α * DefRing.eps 0 β * DefRing.eps 1 γ * algebraMap K R (V α β γ)) = S := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ by
      rw [hp (Equiv.swap 1 2 * Equiv.swap 0 1) α β γ γ α β rfl]; ring
  have h210 : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps 2 α * DefRing.eps 1 β * DefRing.eps 0 γ * algebraMap K R (V α β γ)) = S := by
    rw [Finset.sum_comm]
    rw [show (∑ β : Fin n, ∑ α : Fin n, ∑ γ : Fin n,
        DefRing.eps 2 α * DefRing.eps 1 β * DefRing.eps 0 γ * algebraMap K R (V α β γ)) =
        ∑ β : Fin n, ∑ γ : Fin n, ∑ α : Fin n,
          DefRing.eps 2 α * DefRing.eps 1 β * DefRing.eps 0 γ * algebraMap K R (V α β γ) from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun γ _ ↦ by rw [hp (Equiv.swap 0 2) α β γ γ β α rfl]; ring
  have hR : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      algebraMap K R (V α β γ) *
        (sigmaEps α * sigmaEps β * sigmaEps γ * algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ)))) =
      algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ)) * (6 * S) := by
    simp_rw [sigmaEps_mul_sigmaEps_mul_sigmaEps]
    have hexp : ∀ α β γ : Fin n,
        algebraMap K R (V α β γ) *
          ((DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ +
            DefRing.eps 0 α * DefRing.eps 2 β * DefRing.eps 1 γ +
            DefRing.eps 1 α * DefRing.eps 0 β * DefRing.eps 2 γ +
            DefRing.eps 1 α * DefRing.eps 2 β * DefRing.eps 0 γ +
            DefRing.eps 2 α * DefRing.eps 0 β * DefRing.eps 1 γ +
            DefRing.eps 2 α * DefRing.eps 1 β * DefRing.eps 0 γ) *
            algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ))) =
        algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ)) *
          (DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ * algebraMap K R (V α β γ) +
           DefRing.eps 0 α * DefRing.eps 2 β * DefRing.eps 1 γ * algebraMap K R (V α β γ) +
           DefRing.eps 1 α * DefRing.eps 0 β * DefRing.eps 2 γ * algebraMap K R (V α β γ) +
           DefRing.eps 1 α * DefRing.eps 2 β * DefRing.eps 0 γ * algebraMap K R (V α β γ) +
           DefRing.eps 2 α * DefRing.eps 0 β * DefRing.eps 1 γ * algebraMap K R (V α β γ) +
           DefRing.eps 2 α * DefRing.eps 1 β * DefRing.eps 0 γ * algebraMap K R (V α β γ)) :=
      fun α β γ ↦ by ring
    simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib]
    change algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ)) * (S + _ + _ + _ + _ + _) = _
    rw [h021, h102, h120, h201, h210]; ring
  rw [hR]
  change S = algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ)) * (6 * S)
  calc
    S = algebraMap K R ((6 : K) * algebraMap ℚ K (1 / 6 : ℚ)) * S := by
      rw [h6, map_one, one_mul]
    _ = algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ)) * (6 * S) := by
      simp only [map_mul, map_ofNat]; ring

/-! ### Section 3: Symmetrization of `cubicDefAnsatz` & Perturbative Soundness -/

/-- Symmetric third-order deformational chart ansatz around $x_\star$ over
$\mathrm{Def}_{n,3}(\epsilon)$. -/
def cubicDefSymmAnsatz {N n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (e s : Fin n → Fin N → K)
    (A : Fin n → Fin n → Fin n → K) (D : Fin n → Fin n → Fin n → Fin n → K)
    (a : Fin N) : DefRing n 3 K :=
  algebraMap K (DefRing n 3 K) (xStar a) +
    ∑ α : Fin n, sigmaEps α * algebraMap K (DefRing n 3 K) (s α a) -
    ∑ α : Fin n, ∑ β : Fin n, sigmaEps α * sigmaEps β *
      algebraMap K (DefRing n 3 K)
        (algebraMap ℚ K (1 / 2 : ℚ) * polyHess F xStar (s α) (s β) * polyGrad F xStar a) -
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β *
      algebraMap K (DefRing n 3 K) (algebraMap ℚ K (1 / 2 : ℚ) * A α β γ * e γ a) -
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
      algebraMap K (DefRing n 3 K)
        (algebraMap ℚ K (1 / 6 : ℚ) * polyThirdDeriv F xStar (s α) (s β) (s γ) *
          polyGrad F xStar a) +
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
      algebraMap K (DefRing n 3 K)
        (algebraMap ℚ K (1 / 6 : ℚ) * polyHess F xStar (s α) (polyGrad F xStar) *
          polyHess F xStar (s β) (s γ) * polyGrad F xStar a) +
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
      algebraMap K (DefRing n 3 K)
        (algebraMap ℚ K (1 / 6 : ℚ) * polyHess F xStar (s β) (polyGrad F xStar) *
          polyHess F xStar (s α) (s γ) * polyGrad F xStar a) +
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
      algebraMap K (DefRing n 3 K)
        (algebraMap ℚ K (1 / 6 : ℚ) * polyHess F xStar (s γ) (polyGrad F xStar) *
          polyHess F xStar (s α) (s β) * polyGrad F xStar a) -
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
      algebraMap K (DefRing n 3 K)
        (algebraMap ℚ K (1 / 6 : ℚ) *
          (∑ δ : Fin n, D α β γ δ * e δ a -
            3 * ∑ δ : Fin n,
              A α β δ * polyHess F xStar (s γ) (e δ) * polyGrad F xStar a))

/-- Exact coincidence of `cubicDefSymmAnsatz` with the symmetrization embedding
$\mathcal{I}_{\mathrm{S}}(\mathrm{cubicPertGeneralAnsatz})$. -/
theorem cubicDefSymmAnsatz_eq_symmEmbed {N n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (e s : Fin n → Fin N → K)
    (A : Fin n → Fin n → Fin n → K) (D : Fin n → Fin n → Fin n → Fin n → K) (a : Fin N) :
    cubicDefSymmAnsatz F xStar e s A D a =
      DefRing.symmEmbed n 3 K (cubicPertGeneralAnsatz F xStar e s A D a) := by
  let T : (Fin n → Fin n → Fin n → K) → DefRing n 3 K := fun c ↦
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      sigmaEps α * sigmaEps β * sigmaEps γ * algebraMap K (DefRing n 3 K) (c α β γ)
  have hT_swap12 : ∀ c : Fin n → Fin n → Fin n → K, T (fun α β γ ↦ c β α γ) = T c :=
    fun c ↦ by
      dsimp only [T]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun γ _ ↦ by ring
  have hT_cyc : ∀ c : Fin n → Fin n → Fin n → K, T (fun α β γ ↦ c γ α β) = T c :=
    fun c ↦ by
      dsimp only [T]
      rw [sum3_cycle (fun α β γ ↦
        sigmaEps α * sigmaEps β * sigmaEps γ * algebraMap K (DefRing n 3 K) (c γ α β))]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun γ _ ↦ by ring
  let H1 : Fin n → Fin n → Fin n → K := fun α β γ ↦
    algebraMap ℚ K (1 / 6 : ℚ) * polyHess F xStar (s α) (polyGrad F xStar) *
      polyHess F xStar (s β) (s γ) * polyGrad F xStar a
  have hH_sum : T H1 + T (fun α β γ ↦ H1 β α γ) + T (fun α β γ ↦ H1 γ α β) =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
        algebraMap K (DefRing n 3 K)
          (algebraMap ℚ K (1 / 2 : ℚ) * polyHess F xStar (s α) (polyGrad F xStar) *
            polyHess F xStar (s β) (s γ) * polyGrad F xStar a) := by
    rw [hT_swap12 H1, hT_cyc H1]; dsimp only [T, H1]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hhalf : algebraMap ℚ K (1 / 6 : ℚ) + algebraMap ℚ K (1 / 6 : ℚ) +
        algebraMap ℚ K (1 / 6 : ℚ) = algebraMap ℚ K (1 / 2 : ℚ) := by
      rw [← map_add, ← map_add, show (1 / 6 : ℚ) + 1 / 6 + 1 / 6 = 1 / 2 by norm_num]
    rw [← mul_add, ← mul_add, ← map_add, ← map_add]
    congr 2; rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, ← add_mul, ← add_mul, hhalf]
  let φ := DefRing.symmEmbed n 3 K
  change cubicDefSymmAnsatz F xStar e s A D a = φ (cubicPertGeneralAnsatz F xStar e s A D a)
  simp only [cubicPertGeneralAnsatz, cubicPertAnsatz, map_sub φ, map_add φ, map_mul φ, map_sum φ,
    φ.commutes]
  dsimp only [φ]
  simp_rw [symmEmbed_lam_eq_sigmaEps]
  rw [← hH_sum]; dsimp only [cubicDefSymmAnsatz, T, H1]; abel

/-- Symmetrization of `cubicDefAnsatz` when $t = s = u$, $B = A = C$, $A$ is symmetric in its
lower two indices, and $D$ is $\mathrm{S}_3$-symmetric in its lower three indices. -/
theorem cubicDefAnsatz_symm_eq_cubicDefSymmAnsatz {N n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (e s : Fin n → Fin N → K)
    (A : Fin n → Fin n → Fin n → K) (D : Fin n → Fin n → Fin n → Fin n → K)
    (hA : ∀ α β δ : Fin n, A α β δ = A β α δ)
    (hD : ∀ (τ : Equiv.Perm (Fin 3)) (v : Fin 3 → Fin n) (δ : Fin n),
      D (v (τ 0)) (v (τ 1)) (v (τ 2)) δ = D (v 0) (v 1) (v 2) δ)
    (a : Fin N) :
    cubicDefAnsatz F xStar e s s s A A A D a = cubicDefSymmAnsatz F xStar e s A D a := by
  let R := DefRing n 3 K
  have h1 : (∑ α : Fin n, DefRing.eps 0 α * algebraMap K R (s α a)) +
      (∑ α : Fin n, DefRing.eps 1 α * algebraMap K R (s α a)) +
      (∑ α : Fin n, DefRing.eps 2 α * algebraMap K R (s α a)) =
      ∑ α : Fin n, sigmaEps α * algebraMap K R (s α a) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by simp only [sigmaEps, add_mul]
  have h2_hess : (∑ α : Fin n, ∑ β : Fin n, DefRing.eps 0 α * DefRing.eps 1 β *
        algebraMap K R (polyHess F xStar (s α) (s β) * polyGrad F xStar a)) +
      (∑ α : Fin n, ∑ β : Fin n, DefRing.eps 0 α * DefRing.eps 2 β *
        algebraMap K R (polyHess F xStar (s α) (s β) * polyGrad F xStar a)) +
      (∑ α : Fin n, ∑ β : Fin n, DefRing.eps 1 α * DefRing.eps 2 β *
        algebraMap K R (polyHess F xStar (s α) (s β) * polyGrad F xStar a)) =
      ∑ α : Fin n, ∑ β : Fin n, sigmaEps α * sigmaEps β *
        algebraMap K R (algebraMap ℚ K (1 / 2 : ℚ) * polyHess F xStar (s α) (s β) *
          polyGrad F xStar a) := by
    have hq := quadric_symm_pair_identity (K := K)
      (fun α β ↦ polyHess F xStar (s α) (s β) * polyGrad F xStar a)
      (fun α β ↦ by rw [polyHess_symm])
    simp only [add_mul, Finset.sum_add_distrib] at hq
    change _ = ∑ α : Fin n, ∑ β : Fin n, sigmaEps α * sigmaEps β *
      algebraMap K (DefRing n 3 K) (algebraMap ℚ K (1 / 2 : ℚ) *
        polyHess F xStar (s α) (s β) * polyGrad F xStar a)
    rw [hq]
    exact Finset.sum_congr rfl fun α _ ↦
      Finset.sum_congr rfl fun β _ ↦ by simp only [map_mul]; ring
  have h2_A : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        DefRing.eps 0 α * DefRing.eps 1 β * algebraMap K R (A α β γ * e γ a)) +
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        DefRing.eps 0 α * DefRing.eps 2 β * algebraMap K R (A α β γ * e γ a)) +
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        DefRing.eps 1 α * DefRing.eps 2 β * algebraMap K R (A α β γ * e γ a)) =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β *
        algebraMap K R (algebraMap ℚ K (1 / 2 : ℚ) * A α β γ * e γ a) := by
    rw [sum3_cycle
        (fun α β γ ↦ DefRing.eps 0 α * DefRing.eps 1 β * algebraMap K R (A α β γ * e γ a)),
      sum3_cycle
        (fun α β γ ↦ DefRing.eps 0 α * DefRing.eps 2 β * algebraMap K R (A α β γ * e γ a)),
      sum3_cycle
        (fun α β γ ↦ DefRing.eps 1 α * DefRing.eps 2 β * algebraMap K R (A α β γ * e γ a)),
      sum3_cycle (fun α β γ ↦ sigmaEps α * sigmaEps β *
        algebraMap K R (algebraMap ℚ K (1 / 2 : ℚ) * A α β γ * e γ a)),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hq := quadric_symm_pair_identity (K := K) (fun α β ↦ A α β γ * e γ a)
      (fun α β ↦ by rw [hA α β γ])
    simp only [add_mul, Finset.sum_add_distrib] at hq
    change _ = ∑ α : Fin n, ∑ β : Fin n, sigmaEps α * sigmaEps β *
      algebraMap K (DefRing n 3 K) (algebraMap ℚ K (1 / 2 : ℚ) * A α β γ * e γ a)
    rw [hq]
    exact Finset.sum_congr rfl fun α _ ↦
      Finset.sum_congr rfl fun β _ ↦ by simp only [map_mul]; ring
  have h3_deriv : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
        algebraMap K R (polyThirdDeriv F xStar (s α) (s β) (s γ) * polyGrad F xStar a)) =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
        algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ) * polyThirdDeriv F xStar (s α) (s β) (s γ) *
          polyGrad F xStar a) := by
    change _ = ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
      algebraMap K (DefRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ) *
        polyThirdDeriv F xStar (s α) (s β) (s γ) * polyGrad F xStar a)
    rw [quadric_symm_triple_identity (K := K)
      (fun α β γ ↦ polyThirdDeriv F xStar (s α) (s β) (s γ) * polyGrad F xStar a)
      (fun τ v ↦ congrArg (· * polyGrad F xStar a)
        (polyThirdDeriv_perm F xStar τ (fun i ↦ s (v i))))]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun γ _ ↦ by simp only [map_mul]; ring
  have h3_hess : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
          algebraMap K R (polyHess F xStar (s α) (s β) *
            polyHess F xStar (s γ) (polyGrad F xStar) * polyGrad F xStar a)) +
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
          algebraMap K R (polyHess F xStar (s α) (s γ) *
            polyHess F xStar (s β) (polyGrad F xStar) * polyGrad F xStar a)) +
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
          algebraMap K R (polyHess F xStar (s β) (s γ) *
            polyHess F xStar (s α) (polyGrad F xStar) * polyGrad F xStar a)) =
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
        algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ) * polyHess F xStar (s α) (polyGrad F xStar) *
          polyHess F xStar (s β) (s γ) * polyGrad F xStar a)) +
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
        algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ) * polyHess F xStar (s β) (polyGrad F xStar) *
          polyHess F xStar (s α) (s γ) * polyGrad F xStar a)) +
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
        algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ) * polyHess F xStar (s γ) (polyGrad F xStar) *
          polyHess F xStar (s α) (s β) * polyGrad F xStar a)) := by
    let U₂ : Fin n → Fin n → Fin n → K := fun α β γ ↦
      (polyHess F xStar (s α) (s β) * polyHess F xStar (s γ) (polyGrad F xStar) +
       polyHess F xStar (s α) (s γ) * polyHess F xStar (s β) (polyGrad F xStar) +
       polyHess F xStar (s β) (s γ) * polyHess F xStar (s α) (polyGrad F xStar)) *
        polyGrad F xStar a
    have hU₂ : ∀ (τ : Equiv.Perm (Fin 3)) (v : Fin 3 → Fin n),
        U₂ (v (τ 0)) (v (τ 1)) (v (τ 2)) = U₂ (v 0) (v 1) (v 2) :=
      perm_fin3_symm_of_swaps U₂
        (fun x y z ↦ by dsimp only [U₂]; rw [polyHess_symm F xStar (s y) (s x)]; ring)
        (fun x y z ↦ by dsimp only [U₂]; rw [polyHess_symm F xStar (s z) (s y)]; ring)
    have hL : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ * algebraMap K R (U₂ α β γ)) =
        (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
            algebraMap K R (polyHess F xStar (s α) (s β) *
              polyHess F xStar (s γ) (polyGrad F xStar) * polyGrad F xStar a)) +
        (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
            algebraMap K R (polyHess F xStar (s α) (s γ) *
              polyHess F xStar (s β) (polyGrad F xStar) * polyGrad F xStar a)) +
        (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
            algebraMap K R (polyHess F xStar (s β) (s γ) *
              polyHess F xStar (s α) (polyGrad F xStar) * polyGrad F xStar a)) := by
      simp only [U₂, add_mul, map_add, mul_add, Finset.sum_add_distrib]
    rw [← hL, quadric_symm_triple_identity (K := K) U₂ hU₂]
    have hs1 : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, algebraMap K R (U₂ α β γ) *
        (sigmaEps α * sigmaEps β * sigmaEps γ * algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ)))) =
        (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
          algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ) * polyHess F xStar (s α) (polyGrad F xStar) *
            polyHess F xStar (s β) (s γ) * polyGrad F xStar a)) +
        (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
          algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ) * polyHess F xStar (s β) (polyGrad F xStar) *
            polyHess F xStar (s α) (s γ) * polyGrad F xStar a)) +
        (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
          algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ) * polyHess F xStar (s γ) (polyGrad F xStar) *
            polyHess F xStar (s α) (s β) * polyGrad F xStar a)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      simp only [U₂, add_mul, map_add, map_mul]; ring
    exact hs1
  have h3_A : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
        DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 δ *
          algebraMap K R (A α β γ * polyHess F xStar (s δ) (e γ) * polyGrad F xStar a)) +
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
        DefRing.eps 0 α * DefRing.eps 1 δ * DefRing.eps 2 β *
          algebraMap K R (A α β γ * polyHess F xStar (s δ) (e γ) * polyGrad F xStar a)) +
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
        DefRing.eps 0 δ * DefRing.eps 1 α * DefRing.eps 2 β *
          algebraMap K R (A α β γ * polyHess F xStar (s δ) (e γ) * polyGrad F xStar a)) =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
        algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ) *
          (3 * ∑ δ : Fin n, A α β δ * polyHess F xStar (s γ) (e δ) * polyGrad F xStar a)) := by
    let g : Fin n → Fin n → Fin n → K := fun α β γ ↦
      ∑ δ : Fin n, A α β δ * polyHess F xStar (s γ) (e δ) * polyGrad F xStar a
    have hg1 : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
        DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 δ *
          algebraMap K R (A α β γ * polyHess F xStar (s δ) (e γ) * polyGrad F xStar a)) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ * algebraMap K R (g α β γ) := by
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun γ _ ↦ by simp only [g, map_sum, Finset.mul_sum]
    have hg2 : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
        DefRing.eps 0 α * DefRing.eps 1 δ * DefRing.eps 2 β *
          algebraMap K R (A α β γ * polyHess F xStar (s δ) (e γ) * polyGrad F xStar a)) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ * algebraMap K R (g α γ β) := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [show (∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 δ * DefRing.eps 2 β *
            algebraMap K R (A α β γ * polyHess F xStar (s δ) (e γ) * polyGrad F xStar a)) =
          ∑ β : Fin n, ∑ δ : Fin n, ∑ γ : Fin n,
            DefRing.eps 0 α * DefRing.eps 1 δ * DefRing.eps 2 β *
              algebraMap K R (A α β γ * polyHess F xStar (s δ) (e γ) * polyGrad F xStar a) from
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
      simp only [g, map_sum, Finset.mul_sum]
    have hg3 : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
        DefRing.eps 0 δ * DefRing.eps 1 α * DefRing.eps 2 β *
          algebraMap K R (A α β γ * polyHess F xStar (s δ) (e γ) * polyGrad F xStar a)) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ * algebraMap K R (g β γ α) := by
      rw [show (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
          DefRing.eps 0 δ * DefRing.eps 1 α * DefRing.eps 2 β *
            algebraMap K R (A α β γ * polyHess F xStar (s δ) (e γ) * polyGrad F xStar a)) =
          ∑ α : Fin n, ∑ β : Fin n, ∑ δ : Fin n, ∑ γ : Fin n,
            DefRing.eps 0 δ * DefRing.eps 1 α * DefRing.eps 2 β *
              algebraMap K R (A α β γ * polyHess F xStar (s δ) (e γ) * polyGrad F xStar a) from
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      rw [show (∑ α : Fin n, ∑ β : Fin n, ∑ δ : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 δ * DefRing.eps 1 α * DefRing.eps 2 β *
            algebraMap K R (A α β γ * polyHess F xStar (s δ) (e γ) * polyGrad F xStar a)) =
          ∑ α : Fin n, ∑ δ : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
            DefRing.eps 0 δ * DefRing.eps 1 α * DefRing.eps 2 β *
              algebraMap K R (A α β γ * polyHess F xStar (s δ) (e γ) * polyGrad F xStar a) from
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun γ _ ↦ ?_
      simp only [g, map_sum, Finset.mul_sum]
    let W : Fin n → Fin n → Fin n → K := fun α β γ ↦ g α β γ + g α γ β + g β γ α
    have hW : ∀ (τ : Equiv.Perm (Fin 3)) (v : Fin 3 → Fin n),
        W (v (τ 0)) (v (τ 1)) (v (τ 2)) = W (v 0) (v 1) (v 2) :=
      perm_fin3_symm_of_swaps W
        (fun x y z ↦ by
          have hxy : g y x z = g x y z := Finset.sum_congr rfl fun δ _ ↦ by rw [hA y x δ]
          dsimp only [W]; rw [hxy]; ring)
        (fun x y z ↦ by
          have hyz : g z y x = g y z x := Finset.sum_congr rfl fun δ _ ↦ by rw [hA z y δ]
          dsimp only [W]; rw [hyz]; ring)
    let T : (Fin n → Fin n → Fin n → K) → R := fun c ↦
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
        algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ) * c α β γ)
    have hT2 : T (fun α β γ ↦ g α γ β) = T g := by
      dsimp only [T]; refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring
    have hT3 : T (fun α β γ ↦ g β γ α) = T g := by
      dsimp only [T]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring
    have hW_T : T W = T g + T (fun α β γ ↦ g α γ β) + T (fun α β γ ↦ g β γ α) := by
      dsimp only [T, W]; simp only [mul_add, map_add, Finset.sum_add_distrib]
    have h3T : T g + T g + T g = ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        sigmaEps α * sigmaEps β * sigmaEps γ * algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ) *
          (3 * ∑ δ : Fin n, A α β δ * polyHess F xStar (s γ) (e δ) * polyGrad F xStar a)) := by
      dsimp only [T]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [← mul_add, ← mul_add, ← map_add, ← map_add]
      congr 2; dsimp only [g]; ring
    rw [hg1, hg2, hg3]
    have hL3 : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ * algebraMap K R (g α β γ)) +
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ * algebraMap K R (g α γ β)) +
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ * algebraMap K R (g β γ α)) = T W := by
      have hW_sum : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ * algebraMap K R (g α β γ)) +
        (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ * algebraMap K R (g α γ β)) +
        (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ * algebraMap K R (g β γ α)) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ * algebraMap K R (W α β γ) := by
        simp only [W, map_add, mul_add, Finset.sum_add_distrib]
      rw [hW_sum, quadric_symm_triple_identity (K := K) W hW]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun γ _ ↦ by simp only [map_mul]; ring
    rw [hL3, hW_T, hT2, hT3, h3T]
  have h3_D : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
      DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
        algebraMap K R (D α β γ δ * e δ a)) =
      ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
        algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ) * ∑ δ : Fin n, D α β γ δ * e δ a) := by
    have hswap : ∀ f : Fin n → Fin n → Fin n → Fin n → R,
        (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n, f α β γ δ) =
          ∑ δ : Fin n, ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, f α β γ δ := fun f ↦ by
      rw [show (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n, f α β γ δ) =
          ∑ α : Fin n, ∑ β : Fin n, ∑ δ : Fin n, ∑ γ : Fin n, f α β γ δ from
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      rw [show (∑ α : Fin n, ∑ β : Fin n, ∑ δ : Fin n, ∑ γ : Fin n, f α β γ δ) =
          ∑ α : Fin n, ∑ δ : Fin n, ∑ β : Fin n, ∑ γ : Fin n, f α β γ δ from
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      exact Finset.sum_comm
    have hRHS_expand : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        sigmaEps α * sigmaEps β * sigmaEps γ *
          algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ) * ∑ δ : Fin n, D α β γ δ * e δ a)) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n,
          sigmaEps α * sigmaEps β * sigmaEps γ *
            algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ) * (D α β γ δ * e δ a)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.mul_sum, map_sum]
    rw [hRHS_expand,
      hswap (fun α β γ δ ↦ DefRing.eps 0 α * DefRing.eps 1 β * DefRing.eps 2 γ *
        algebraMap K R (D α β γ δ * e δ a)),
      hswap (fun α β γ δ ↦ sigmaEps α * sigmaEps β * sigmaEps γ *
        algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ) * (D α β γ δ * e δ a)))]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [quadric_symm_triple_identity (K := K) (fun α β γ ↦ D α β γ δ * e δ a)
      (fun τ v ↦ by rw [hD τ v δ])]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun γ _ ↦ by simp only [map_mul]; ring
  have hRHS_sub : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
      algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ) *
        (∑ δ : Fin n, D α β γ δ * e δ a -
          3 * ∑ δ : Fin n, A α β δ * polyHess F xStar (s γ) (e δ) * polyGrad F xStar a))) =
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
        algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ) * ∑ δ : Fin n, D α β γ δ * e δ a)) -
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, sigmaEps α * sigmaEps β * sigmaEps γ *
        algebraMap K R (algebraMap ℚ K (1 / 6 : ℚ) *
          (3 * ∑ δ : Fin n, A α β δ * polyHess F xStar (s γ) (e δ) * polyGrad F xStar a))) := by
    simp only [mul_sub, map_sub, Finset.sum_sub_distrib]
  dsimp only [cubicDefSymmAnsatz]
  rw [← h1, ← h2_hess, ← h2_A, ← h3_deriv,
    add_assoc _ (∑ α, ∑ β, ∑ γ, sigmaEps α * sigmaEps β * sigmaEps γ *
      algebraMap K (DefRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ) *
        polyHess F xStar (s α) (polyGrad F xStar) * polyHess F xStar (s β) (s γ) *
        polyGrad F xStar a)),
    add_assoc _ (_ + _), ← h3_hess, hRHS_sub, ← h3_D, ← h3_A]
  rw [cubicDefAnsatz_def]; abel

/-- Realization of the symmetric third-order deformational chart ansatz as
$\mathcal{I}_{\mathrm{S}}(\mathrm{cubicPertGeneralAnsatz})$. -/
theorem cubicDefAnsatz_symm_eq_symmEmbed {N n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K) (e s : Fin n → Fin N → K)
    (A : Fin n → Fin n → Fin n → K) (D : Fin n → Fin n → Fin n → Fin n → K)
    (hA : ∀ α β δ : Fin n, A α β δ = A β α δ)
    (hD : ∀ (τ : Equiv.Perm (Fin 3)) (v : Fin 3 → Fin n) (δ : Fin n),
      D (v (τ 0)) (v (τ 1)) (v (τ 2)) δ = D (v 0) (v 1) (v 2) δ)
    (a : Fin N) :
    cubicDefAnsatz F xStar e s s s A A A D a =
      DefRing.symmEmbed n 3 K (cubicPertGeneralAnsatz F xStar e s A D a) :=
  (cubicDefAnsatz_symm_eq_cubicDefSymmAnsatz F xStar e s A D hA hD a).trans
    (cubicDefSymmAnsatz_eq_symmEmbed F xStar e s A D a)

/-- Realization of the symmetric third-order deformational chart ansatz on quadric hypersurfaces
as $\mathcal{I}_{\mathrm{S}}(\mathrm{cubicPertAnsatz})$. -/
theorem cubicDefAnsatz_symm_eq_symmEmbed_of_totalDegree_le_two {N n : ℕ} {K : Type*} [CommRing K]
    [Algebra ℚ K] (F : MvPolynomial (Fin N) K) (hF : F.totalDegree ≤ 2)
    (xStar : Fin N → K) (e s : Fin n → Fin N → K)
    (A : Fin n → Fin n → Fin n → K) (D : Fin n → Fin n → Fin n → Fin n → K)
    (hA : ∀ α β δ : Fin n, A α β δ = A β α δ)
    (hD : ∀ (τ : Equiv.Perm (Fin 3)) (v : Fin 3 → Fin n) (δ : Fin n),
      D (v (τ 0)) (v (τ 1)) (v (τ 2)) δ = D (v 0) (v 1) (v 2) δ)
    (a : Fin N) :
    cubicDefAnsatz F xStar e s s s A A A D a =
      DefRing.symmEmbed n 3 K (cubicPertAnsatz F xStar e s A D a) := by
  rw [← cubicPertGeneralAnsatz_eq_of_totalDegree_le_two F hF]
  exact cubicDefAnsatz_symm_eq_symmEmbed F xStar e s A D hA hD a

private theorem pert_symm2_eq {n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (f : Fin n → Fin n → K) :
    (∑ α : Fin n, ∑ β : Fin n,
      PertRing.lam α * PertRing.lam β * algebraMap K (PertRing n 3 K) (f α β)) =
    ∑ α : Fin n, ∑ β : Fin n, PertRing.lam α * PertRing.lam β *
      algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 2 : ℚ) * (f α β + f β α)) := by
  have hswap : (∑ α : Fin n, ∑ β : Fin n,
      PertRing.lam α * PertRing.lam β * algebraMap K (PertRing n 3 K) (f β α)) =
      ∑ α : Fin n, ∑ β : Fin n,
        PertRing.lam α * PertRing.lam β * algebraMap K (PertRing n 3 K) (f α β) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
      rw [mul_comm (PertRing.lam β)]
  have h2 : (2 : K) * algebraMap ℚ K (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul, show (2 : ℚ) * (1 / 2 : ℚ) = 1 by norm_num,
      map_one]
  have hR : (∑ α : Fin n, ∑ β : Fin n, PertRing.lam α * PertRing.lam β *
      algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 2 : ℚ) * (f α β + f β α))) =
      algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 2 : ℚ)) *
        (2 * ∑ α : Fin n, ∑ β : Fin n,
          PertRing.lam α * PertRing.lam β * algebraMap K (PertRing n 3 K) (f α β)) := by
    have h1 : (∑ α : Fin n, ∑ β : Fin n, PertRing.lam α * PertRing.lam β *
        algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 2 : ℚ) * (f α β + f β α))) =
        algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 2 : ℚ)) *
          ((∑ α : Fin n, ∑ β : Fin n,
              PertRing.lam α * PertRing.lam β * algebraMap K (PertRing n 3 K) (f α β)) +
           (∑ α : Fin n, ∑ β : Fin n,
              PertRing.lam α * PertRing.lam β * algebraMap K (PertRing n 3 K) (f β α))) := by
      simp only [map_mul, map_add, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
    rw [h1, hswap]; ring
  rw [hR]
  calc (∑ α : Fin n, ∑ β : Fin n,
        PertRing.lam α * PertRing.lam β * algebraMap K (PertRing n 3 K) (f α β))
      = algebraMap K (PertRing n 3 K) ((2 : K) * algebraMap ℚ K (1 / 2 : ℚ)) *
          (∑ α : Fin n, ∑ β : Fin n,
            PertRing.lam α * PertRing.lam β * algebraMap K (PertRing n 3 K) (f α β)) := by
        rw [h2, map_one, one_mul]
    _ = _ := by simp only [map_mul, map_ofNat]; ring

private theorem pert_symm3_eq {n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (g : Fin n → Fin n → Fin n → K) :
    (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      PertRing.lam α * PertRing.lam β * PertRing.lam γ *
        algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ) * g α β γ)) =
    ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      PertRing.lam α * PertRing.lam β * PertRing.lam γ *
        algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ) *
          (algebraMap ℚ K (1 / 6 : ℚ) * ∑ τ : Equiv.Perm (Fin 3),
            g (![α, β, γ] (τ 0)) (![α, β, γ] (τ 1)) (![α, β, γ] (τ 2)))) := by
  have h6 : (6 : K) * algebraMap ℚ K (1 / 6 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 6, ← map_mul, show (6 : ℚ) * (1 / 6 : ℚ) = 1 by norm_num,
      map_one]
  let term : (Fin n × Fin n × Fin n) → PertRing n 3 K := fun x ↦
    PertRing.lam x.1 * PertRing.lam x.2.1 * PertRing.lam x.2.2 *
      algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ) * g x.1 x.2.1 x.2.2)
  let L : PertRing n 3 K := ∑ x : Fin n × Fin n × Fin n, term x
  have hprod_sum : ∀ f : (Fin n × Fin n × Fin n) → PertRing n 3 K,
      (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, f (α, β, γ)) =
        ∑ x : Fin n × Fin n × Fin n, f x := fun f ↦
    ((Fintype.sum_prod_type f).trans
      (Finset.sum_congr rfl fun α _ ↦ Fintype.sum_prod_type fun y ↦ f (α, y))).symm
  have hL_eq : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      PertRing.lam α * PertRing.lam β * PertRing.lam γ *
        algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ) * g α β γ)) = L :=
    hprod_sum term
  have hperm : ∀ τ : Equiv.Perm (Fin 3),
      (∑ x : Fin n × Fin n × Fin n,
        PertRing.lam x.1 * PertRing.lam x.2.1 * PertRing.lam x.2.2 *
          algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ) *
            g (![x.1, x.2.1, x.2.2] (τ 0)) (![x.1, x.2.1, x.2.2] (τ 1))
              (![x.1, x.2.1, x.2.2] (τ 2)))) = L := by
    intro τ
    let eτ : (Fin n × Fin n × Fin n) ≃ (Fin n × Fin n × Fin n) :=
      { toFun := fun x ↦ (![x.1, x.2.1, x.2.2] (τ 0), ![x.1, x.2.1, x.2.2] (τ 1),
          ![x.1, x.2.1, x.2.2] (τ 2))
        invFun := fun x ↦ (![x.1, x.2.1, x.2.2] (τ⁻¹ 0), ![x.1, x.2.1, x.2.2] (τ⁻¹ 1),
          ![x.1, x.2.1, x.2.2] (τ⁻¹ 2))
        left_inv := fun ⟨α, β, γ⟩ ↦ by
          let v : Fin 3 → Fin n := ![α, β, γ]
          have hv : ![v (τ 0), v (τ 1), v (τ 2)] = v ∘ τ := by ext i; fin_cases i <;> rfl
          have h0 : ![v (τ 0), v (τ 1), v (τ 2)] (τ⁻¹ 0) = α := by
            rw [hv]; exact congrArg v (τ.apply_symm_apply 0)
          have h1 : ![v (τ 0), v (τ 1), v (τ 2)] (τ⁻¹ 1) = β := by
            rw [hv]; exact congrArg v (τ.apply_symm_apply 1)
          have h2 : ![v (τ 0), v (τ 1), v (τ 2)] (τ⁻¹ 2) = γ := by
            rw [hv]; exact congrArg v (τ.apply_symm_apply 2)
          exact Prod.ext h0 (Prod.ext h1 h2)
        right_inv := fun ⟨α, β, γ⟩ ↦ by
          let v : Fin 3 → Fin n := ![α, β, γ]
          have hv : ![v (τ⁻¹ 0), v (τ⁻¹ 1), v (τ⁻¹ 2)] = v ∘ ⇑(τ⁻¹) := by
            ext i; fin_cases i <;> rfl
          have h0 : ![v (τ⁻¹ 0), v (τ⁻¹ 1), v (τ⁻¹ 2)] (τ 0) = α := by
            rw [hv]; exact congrArg v (τ.symm_apply_apply 0)
          have h1 : ![v (τ⁻¹ 0), v (τ⁻¹ 1), v (τ⁻¹ 2)] (τ 1) = β := by
            rw [hv]; exact congrArg v (τ.symm_apply_apply 1)
          have h2 : ![v (τ⁻¹ 0), v (τ⁻¹ 1), v (τ⁻¹ 2)] (τ 2) = γ := by
            rw [hv]; exact congrArg v (τ.symm_apply_apply 2)
          exact Prod.ext h0 (Prod.ext h1 h2) }
    refine Fintype.sum_equiv eτ _ term fun ⟨α, β, γ⟩ ↦ ?_
    dsimp only [eτ, term]; congr 1
    have hlam : (∏ i : Fin 3, PertRing.lam (![α, β, γ] (τ i)) : PertRing n 3 K) =
        ∏ i : Fin 3, PertRing.lam (![α, β, γ] i) :=
      Equiv.prod_comp τ (fun i ↦ PertRing.lam (![α, β, γ] i))
    simpa [Fin.prod_univ_three, mul_assoc] using hlam.symm
  have hR_eq : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
      PertRing.lam α * PertRing.lam β * PertRing.lam γ *
        algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ) *
          (algebraMap ℚ K (1 / 6 : ℚ) * ∑ τ : Equiv.Perm (Fin 3),
            g (![α, β, γ] (τ 0)) (![α, β, γ] (τ 1)) (![α, β, γ] (τ 2))))) =
      algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ)) * (6 * L) := by
    have hprod : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        PertRing.lam α * PertRing.lam β * PertRing.lam γ *
          algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ) *
            (algebraMap ℚ K (1 / 6 : ℚ) *
              ∑ τ : Equiv.Perm (Fin 3),
                g (![α, β, γ] (τ 0)) (![α, β, γ] (τ 1)) (![α, β, γ] (τ 2))))) =
        ∑ x : Fin n × Fin n × Fin n,
          PertRing.lam x.1 * PertRing.lam x.2.1 * PertRing.lam x.2.2 *
            algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ) *
              (algebraMap ℚ K (1 / 6 : ℚ) *
                ∑ τ : Equiv.Perm (Fin 3),
                  g (![x.1, x.2.1, x.2.2] (τ 0)) (![x.1, x.2.1, x.2.2] (τ 1))
                    (![x.1, x.2.1, x.2.2] (τ 2)))) :=
      hprod_sum fun x ↦ PertRing.lam x.1 * PertRing.lam x.2.1 * PertRing.lam x.2.2 *
        algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ) *
          (algebraMap ℚ K (1 / 6 : ℚ) *
            ∑ τ : Equiv.Perm (Fin 3),
              g (![x.1, x.2.1, x.2.2] (τ 0)) (![x.1, x.2.1, x.2.2] (τ 1))
                (![x.1, x.2.1, x.2.2] (τ 2))))
    have hexp : ∀ x : Fin n × Fin n × Fin n,
        PertRing.lam x.1 * PertRing.lam x.2.1 * PertRing.lam x.2.2 *
          algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ) *
            (algebraMap ℚ K (1 / 6 : ℚ) *
              ∑ τ : Equiv.Perm (Fin 3),
                g (![x.1, x.2.1, x.2.2] (τ 0)) (![x.1, x.2.1, x.2.2] (τ 1))
                  (![x.1, x.2.1, x.2.2] (τ 2)))) =
        algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ)) *
          ∑ τ : Equiv.Perm (Fin 3),
            PertRing.lam x.1 * PertRing.lam x.2.1 * PertRing.lam x.2.2 *
              algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ) *
                g (![x.1, x.2.1, x.2.2] (τ 0)) (![x.1, x.2.1, x.2.2] (τ 1))
                  (![x.1, x.2.1, x.2.2] (τ 2))) := fun x ↦ by
      simp only [Finset.mul_sum, map_sum, map_mul]
      exact Finset.sum_congr rfl fun τ _ ↦ by ring
    rw [hprod]; simp_rw [hexp]; rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    simp [Nat.factorial, nsmul_eq_mul]
  rw [hL_eq, hR_eq]
  calc
    L = algebraMap K (PertRing n 3 K) ((6 : K) * algebraMap ℚ K (1 / 6 : ℚ)) * L := by
      rw [h6, map_one, one_mul]
    _ = algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ)) * (6 * L) := by
      simp only [map_mul, map_ofNat]; ring

/-- Soundness of the general third-order perturbative chart ansatz `cubicPertGeneralAnsatz` over
$\mathrm{Pert}_{n,3}(\lambda)$ for arbitrary (not necessarily symmetric) symbols $A, B$. -/
theorem aeval_cubicPertGeneralAnsatz_eq_zero {N n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : MvPolynomial (Fin N) K) (xStar : Fin N → K)
    (hxStar : MvPolynomial.eval xStar F = 0)
    (hgrad : dotProd (polyGrad F xStar) (polyGrad F xStar) = 1)
    (e s : Fin n → Fin N → K)
    (he : ∀ γ : Fin n, dotProd (polyGrad F xStar) (e γ) = 0)
    (hs : ∀ α : Fin n, dotProd (polyGrad F xStar) (s α) = 0)
    (A : Fin n → Fin n → Fin n → K) (B : Fin n → Fin n → Fin n → Fin n → K) :
    MvPolynomial.aeval (cubicPertGeneralAnsatz F xStar e s A B) F = 0 := by
  let As : Fin n → Fin n → Fin n → K := fun α β γ ↦
    algebraMap ℚ K (1 / 2 : ℚ) * (A α β γ + A β α γ)
  let Bs : Fin n → Fin n → Fin n → Fin n → K := fun α β γ δ ↦
    algebraMap ℚ K (1 / 6 : ℚ) *
      ∑ τ : Equiv.Perm (Fin 3), B (![α, β, γ] (τ 0)) (![α, β, γ] (τ 1)) (![α, β, γ] (τ 2)) δ
  have hAs : ∀ α β δ, As α β δ = As β α δ := fun α β δ ↦ by dsimp only [As]; ring
  have hBs : ∀ (τ : Equiv.Perm (Fin 3)) (v : Fin 3 → Fin n) (δ : Fin n),
      Bs (v (τ 0)) (v (τ 1)) (v (τ 2)) δ = Bs (v 0) (v 1) (v 2) δ := by
    intro τ v δ; dsimp only [Bs]; congr 1
    have hvec : ![v (τ 0), v (τ 1), v (τ 2)] = v ∘ τ := by ext i; fin_cases i <;> rfl
    have hv : ![v 0, v 1, v 2] = v := by ext i; fin_cases i <;> rfl
    rw [hvec, hv]
    exact Equiv.sum_comp (Equiv.mulLeft τ)
      (fun σ : Equiv.Perm (Fin 3) ↦ B (v (σ 0)) (v (σ 1)) (v (σ 2)) δ)
  have hsymm_eq : cubicPertGeneralAnsatz F xStar e s A B =
      cubicPertGeneralAnsatz F xStar e s As Bs := by
    ext a; dsimp only [cubicPertGeneralAnsatz, cubicPertAnsatz]
    have hA1 : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, PertRing.lam α * PertRing.lam β *
        algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 2 : ℚ) * A α β γ * e γ a)) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, PertRing.lam α * PertRing.lam β *
          algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 2 : ℚ) * As α β γ * e γ a) := by
      rw [sum3_cycle (fun α β γ ↦ PertRing.lam α * PertRing.lam β *
          algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 2 : ℚ) * A α β γ * e γ a)),
        sum3_cycle (fun α β γ ↦ PertRing.lam α * PertRing.lam β *
          algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 2 : ℚ) * As α β γ * e γ a))]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [pert_symm2_eq (fun α β ↦ algebraMap ℚ K (1 / 2 : ℚ) * A α β γ * e γ a)]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
        dsimp only [As]; congr 1; ring
    have hA2 : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        PertRing.lam α * PertRing.lam β * PertRing.lam γ * algebraMap K (PertRing n 3 K)
          (algebraMap ℚ K (1 / 6 : ℚ) *
            (3 * ∑ δ : Fin n, A α β δ * polyHess F xStar (s γ) (e δ) * polyGrad F xStar a))) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          PertRing.lam α * PertRing.lam β * PertRing.lam γ * algebraMap K (PertRing n 3 K)
            (algebraMap ℚ K (1 / 6 : ℚ) *
              (3 * ∑ δ : Fin n, As α β δ * polyHess F xStar (s γ) (e δ) * polyGrad F xStar a)) := by
      simp only [Finset.mul_sum, map_sum]
      rw [sum4_swap_pairs (fun α β γ δ ↦ PertRing.lam α * PertRing.lam β * PertRing.lam γ *
          algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ) *
            (3 * (A α β δ * polyHess F xStar (s γ) (e δ) * polyGrad F xStar a)))),
        sum4_swap_pairs (fun α β γ δ ↦ PertRing.lam α * PertRing.lam β * PertRing.lam γ *
          algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ) *
            (3 * (As α β δ * polyHess F xStar (s γ) (e δ) * polyGrad F xStar a))))]
      refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
      have hmul : ∀ f : Fin n → Fin n → K,
          (∑ α : Fin n, ∑ β : Fin n, PertRing.lam α * PertRing.lam β * PertRing.lam γ *
            algebraMap K (PertRing n 3 K) (f α β)) =
          PertRing.lam γ * ∑ α : Fin n, ∑ β : Fin n, PertRing.lam α * PertRing.lam β *
            algebraMap K (PertRing n 3 K) (f α β) := fun f ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ ↦ by ring
      rw [hmul, hmul, pert_symm2_eq (fun α β ↦ algebraMap ℚ K (1 / 6 : ℚ) *
        (3 * (A α β δ * polyHess F xStar (s γ) (e δ) * polyGrad F xStar a)))]
      congr 1; exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
        dsimp only [As]; congr 1; ring
    have hB_eq : (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
        PertRing.lam α * PertRing.lam β * PertRing.lam γ * algebraMap K (PertRing n 3 K)
          (algebraMap ℚ K (1 / 6 : ℚ) * ∑ δ : Fin n, B α β γ δ * e δ a)) =
        ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          PertRing.lam α * PertRing.lam β * PertRing.lam γ * algebraMap K (PertRing n 3 K)
            (algebraMap ℚ K (1 / 6 : ℚ) * ∑ δ : Fin n, Bs α β γ δ * e δ a) := by
      simp only [Finset.mul_sum, map_sum]
      rw [sum4_cycle_last (fun α β γ δ ↦ PertRing.lam α * PertRing.lam β * PertRing.lam γ *
          algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ) * (B α β γ δ * e δ a))),
        sum4_cycle_last (fun α β γ δ ↦ PertRing.lam α * PertRing.lam β * PertRing.lam γ *
          algebraMap K (PertRing n 3 K) (algebraMap ℚ K (1 / 6 : ℚ) * (Bs α β γ δ * e δ a)))]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [pert_symm3_eq (fun α β γ ↦ B α β γ δ * e δ a)]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun γ _ ↦ by
          dsimp only [Bs]; congr 2; rw [← Finset.sum_mul]; ring
    have hsub : ∀ (A' : Fin n → Fin n → Fin n → K) (B' : Fin n → Fin n → Fin n → Fin n → K),
        (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          PertRing.lam α * PertRing.lam β * PertRing.lam γ *
            algebraMap K (PertRing n 3 K)
              (algebraMap ℚ K (1 / 6 : ℚ) *
                (∑ δ : Fin n, B' α β γ δ * e δ a -
                  3 * ∑ δ : Fin n,
                    A' α β δ * polyHess F xStar (s γ) (e δ) * polyGrad F xStar a))) =
        (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          PertRing.lam α * PertRing.lam β * PertRing.lam γ *
            algebraMap K (PertRing n 3 K)
              (algebraMap ℚ K (1 / 6 : ℚ) * ∑ δ : Fin n, B' α β γ δ * e δ a)) -
        (∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
          PertRing.lam α * PertRing.lam β * PertRing.lam γ *
            algebraMap K (PertRing n 3 K)
              (algebraMap ℚ K (1 / 6 : ℚ) *
                (3 * ∑ δ : Fin n,
                  A' α β δ * polyHess F xStar (s γ) (e δ) * polyGrad F xStar a))) :=
      fun A' B' ↦ by simp only [mul_sub, map_sub, Finset.sum_sub_distrib]
    rw [hA1, hsub A B, hsub As Bs, hB_eq, hA2]
  rw [hsymm_eq]
  apply DefRing.symmEmbed_injective n 3 K
  rw [map_zero, MvPolynomial.comp_aeval_apply]
  have hmap : (fun a ↦ DefRing.symmEmbed n 3 K (cubicPertGeneralAnsatz F xStar e s As Bs a)) =
      cubicDefAnsatz F xStar e s s s As As As Bs := by
    ext a; exact (cubicDefAnsatz_symm_eq_symmEmbed F xStar e s As Bs hAs hBs a).symm
  rw [hmap]
  exact aeval_cubicDefAnsatz_eq_zero F xStar hxStar hgrad e s s s he hs hs hs As As As Bs

/-- Soundness of the third-order perturbative chart ansatz `cubicPertAnsatz` for a quadric
hypersurface $F = 0$ ($\deg F \le 2$) over $\mathrm{Pert}_{n,3}(\lambda)$. -/
theorem aeval_cubicPertAnsatz_eq_zero {N n : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]
    (F : MvPolynomial (Fin N) K) (hF : F.totalDegree ≤ 2) (xStar : Fin N → K)
    (hxStar : MvPolynomial.eval xStar F = 0)
    (hgrad : dotProd (polyGrad F xStar) (polyGrad F xStar) = 1)
    (e s : Fin n → Fin N → K)
    (he : ∀ γ : Fin n, dotProd (polyGrad F xStar) (e γ) = 0)
    (hs : ∀ α : Fin n, dotProd (polyGrad F xStar) (s α) = 0)
    (A : Fin n → Fin n → Fin n → K) (B : Fin n → Fin n → Fin n → Fin n → K) :
    MvPolynomial.aeval (cubicPertAnsatz F xStar e s A B) F = 0 := by
  rw [← cubicPertGeneralAnsatz_eq_of_totalDegree_le_two F hF]
  exact aeval_cubicPertGeneralAnsatz_eq_zero F xStar hxStar hgrad e s he hs A B

end Papers.arxiv_2504_12479

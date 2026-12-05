module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. Naghizadeh Ardabili, Omid Yahyayi
   Monem, Morteza Nattagh Najafi, Hosein Mohammadzadeh, "Haldane-Inspired Generalized
   Statistics", arXiv:2511.02546 (v1), https://arxiv.org/abs/2511.02546v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Haldane Statistics and Haldane-Inspired $\alpha$-Statistics

Formalizes Sections 2 and 3 of M. H. Naghizadeh Ardabili, Omid Yahyayi Monem,
M. Nattagh Najafi, and H. Mohammadzadeh, *Haldane-Inspired Generalized Statistics*
(`arXiv:2511.02546v1`, `BPT.tex:75-198`).

## Main declarations

* Section 2 (`BPT.tex:75-126`): `boseWeight`, `fermiWeight`, `haldaneWeight`,
  `hilbertDimVariation`, `boltzmannEntropy`, `totalHaldaneWeight`, `totalHaldaneWeight_zero`,
  `totalHaldaneWeight_one`, `totalHaldaneEntropy_eq_sum`, `haldaneOccupEq`, `haldaneRhoEq`,
  `haldaneOccupEq_iff_haldaneRhoEq`, `haldaneRhoEq_zero_iff`, `haldaneRhoEq_one_iff`,
  `existsUnique_haldaneRho`, `existsUnique_haldaneRho_zero`, `existsUnique_haldaneOccup`,
  `existsUnique_haldaneOccup_zero`.
* Section 3 (`BPT.tex:129-198`): `alphaWeight`, `fermiWeight_div_boseWeight`,
  `alphaWeight_eq_rpow`, `hyperbosonic_weight_gt_bose`, `alphaWeight_le_boseWeight`,
  `alphaWeight_lt_boseWeight_of_pos`, `log_alphaWeight_affine`,
  `alphaWeight_half_lt_haldaneWeight_half`, `totalAlphaWeight`, `totalAlphaEntropy_decomp`,
  `stirlingLogWeight`, `paperEq15LogWeight`, `paper_eq15_counterexample`,
  `stirlingPerStateEntropy`, `hasDerivAt_stirlingLogWeight`, `hasDerivAt_stirlingPerStateEntropy`,
  `alphaOccupEq`, `stirling_lagrange_stationarity_iff`, `stirling_limit_deriv_eq`,
  `alphaAuxEq`, `alphaOccupEq_iff_alphaAuxEq`, `existsUnique_alphaOccup`,
  `existsUnique_alphaOccup_zero`, `alphaOccup_strictAnti`,
  `weightsAndDistributions_nonvacuity_witness`.

## Formalization notes

* In Eq. (15) (`BPT.tex:160-163`), the Stirling approximation of $\ln W(\alpha)$ omits the
  $N_i$-independent fermionic term $+\alpha \sum_i G_i \ln G_i$. `stirlingLogWeight` restores
  this term so that $S(\alpha) = (1 - \alpha) S_B + \alpha S_F$ matches Eq. (14) consistently;
  the derivative with respect to $N_i$ and the resulting Eq. (16) are unaffected.
-/

public section

namespace Papers.arxiv_2511_02546

open scoped BigOperators

/-! ### Section 2: Haldane fractional exclusion statistics -/

/-- Number of bosonic microstate configurations $W_i^B = \binom{N_i + G_i - 1}{N_i}$ for
distributing $N$ indistinguishable particles across $G$ states (`BPT.tex:81`). -/
@[expose] def boseWeight (N G : ℕ) : ℕ :=
  Nat.choose (N + G - 1) N

/-- Number of fermionic microstate configurations $W_i^F = \binom{G_i}{N_i}$ for distributing
$N$ indistinguishable particles across $G$ states (`BPT.tex:82`). -/
@[expose] def fermiWeight (N G : ℕ) : ℕ :=
  Nat.choose G N

/-- Factorial identity $W_i^B \cdot N_i! (G_i - 1)! = (N_i + G_i - 1)!$ for $G_i \ge 1$
(`BPT.tex:81`). -/
theorem boseWeight_mul_factorial {N G : ℕ} (hG : 1 ≤ G) :
    boseWeight N G * (Nat.factorial N * Nat.factorial (G - 1)) = Nat.factorial (N + G - 1) := by
  have hsub : N + G - 1 - N = G - 1 := by omega
  rw [boseWeight, ← hsub, ← mul_assoc]
  exact Nat.choose_mul_factorial_mul_factorial (by omega)

/-- Factorial identity $W_i^F \cdot N_i! (G_i - N_i)! = G_i!$ for $N_i \le G_i$
(`BPT.tex:82`). -/
theorem fermiWeight_mul_factorial {N G : ℕ} (hNG : N ≤ G) :
    fermiWeight N G * (Nat.factorial N * Nat.factorial (G - N)) = Nat.factorial G := by
  rw [fermiWeight, ← mul_assoc]
  exact Nat.choose_mul_factorial_mul_factorial hNG

/-- Positivity of `boseWeight` whenever $G \ge 1$. -/
theorem boseWeight_pos {N G : ℕ} (hG : 1 ≤ G) : 0 < boseWeight N G :=
  Nat.choose_pos (by omega)

/-- Positivity of `fermiWeight` whenever $N \le G$. -/
theorem fermiWeight_pos {N G : ℕ} (hNG : N ≤ G) : 0 < fermiWeight N G :=
  Nat.choose_pos hNG

/-- Haldane's generalized statistical weight $W_i(g)$ using the continuous Gamma extension
$\Gamma(x + 1)$ of factorials (`BPT.tex:87`). -/
@[expose] noncomputable def haldaneWeight (g : ℝ) (N G : ℕ) : ℝ :=
  Real.Gamma ((G : ℝ) + ((N : ℝ) - 1) * (1 - g) + 1) /
    ((Nat.factorial N : ℝ) * Real.Gamma ((G : ℝ) - g * (N : ℝ) - (1 - g) + 1))

/-- At $g = 0$, Haldane's weight reduces to the bosonic weight $W_i^B$ (`BPT.tex:77,87`). -/
theorem haldaneWeight_zero {N G : ℕ} (hG : 1 ≤ G) :
    haldaneWeight 0 N G = (boseWeight N G : ℝ) := by
  rw [haldaneWeight]
  have h1 : (G : ℝ) + ((N : ℝ) - 1) * (1 - (0 : ℝ)) + 1 = ((N + G - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
  have h2 : (G : ℝ) - 0 * (N : ℝ) - (1 - (0 : ℝ)) + 1 = ((G - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hG, Nat.cast_one]; ring
  rw [h1, h2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, div_eq_iff (by positivity)]
  exact_mod_cast (boseWeight_mul_factorial hG).symm

/-- At $g = 1$, Haldane's weight reduces to the fermionic weight $W_i^F$ (`BPT.tex:77,87`). -/
theorem haldaneWeight_one {N G : ℕ} (hNG : N ≤ G) :
    haldaneWeight 1 N G = (fermiWeight N G : ℝ) := by
  rw [haldaneWeight]
  have h1 : (G : ℝ) + ((N : ℝ) - 1) * (1 - (1 : ℝ)) + 1 = (G : ℝ) + 1 := by ring
  have h2 : (G : ℝ) - 1 * (N : ℝ) - (1 - (1 : ℝ)) + 1 = ((G - N : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hNG]; ring
  rw [h1, h2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, div_eq_iff (by positivity)]
  exact_mod_cast (fermiWeight_mul_factorial hNG).symm

/-- Change in dimension $\Delta d = -g \Delta N$ of the accessible single-particle Hilbert space
upon adding $\Delta N$ particles (`BPT.tex:94`). -/
@[expose] def hilbertDimVariation (g deltaN : ℝ) : ℝ :=
  -g * deltaN

/-- Boltzmann entropy $S = k_B \ln W$ (`BPT.tex:100`). -/
@[expose] noncomputable def boltzmannEntropy (kB W : ℝ) : ℝ :=
  kB * Real.log W

/-- Total Haldane configuration weight $W(g) = \prod_i W_i(g)$ across energy levels
(`BPT.tex:101`). -/
@[expose] noncomputable def totalHaldaneWeight {ι : Type*} [Fintype ι] (g : ℝ) (N G : ι → ℕ) :
    ℝ :=
  ∏ i : ι, haldaneWeight g (N i) (G i)

/-- At $g = 0$, the total Haldane weight reduces to the product of bosonic weights
$\prod_i W_i^B$ (`BPT.tex:77,101`). -/
theorem totalHaldaneWeight_zero {ι : Type*} [Fintype ι] (N G : ι → ℕ) (hG : ∀ i, 1 ≤ G i) :
    totalHaldaneWeight 0 N G = ∏ i : ι, (boseWeight (N i) (G i) : ℝ) := by
  simp only [totalHaldaneWeight]
  exact Finset.prod_congr rfl fun i _ ↦ haldaneWeight_zero (hG i)

/-- At $g = 1$, the total Haldane weight reduces to the product of fermionic weights
$\prod_i W_i^F$ (`BPT.tex:77,101`). -/
theorem totalHaldaneWeight_one {ι : Type*} [Fintype ι] (N G : ι → ℕ) (hNG : ∀ i, N i ≤ G i) :
    totalHaldaneWeight 1 N G = ∏ i : ι, (fermiWeight (N i) (G i) : ℝ) := by
  simp only [totalHaldaneWeight]
  exact Finset.prod_congr rfl fun i _ ↦ haldaneWeight_one (hNG i)

/-- Additivity of the total Haldane Boltzmann entropy
$S = k_B \ln W(g) = \sum_i k_B \ln W_i(g)$ when all level weights are positive
(`BPT.tex:98-101`). -/
theorem totalHaldaneEntropy_eq_sum {ι : Type*} [Fintype ι] (kB g : ℝ) (N G : ι → ℕ)
    (hpos : ∀ i, 0 < haldaneWeight g (N i) (G i)) :
    boltzmannEntropy kB (totalHaldaneWeight g N G) =
      ∑ i : ι, boltzmannEntropy kB (haldaneWeight g (N i) (G i)) := by
  simp only [boltzmannEntropy, totalHaldaneWeight]
  rw [Real.log_prod fun i _ ↦ (hpos i).ne', Finset.mul_sum]

/-- Haldane-Wu implicit equation for the average occupation number $n_i(g)$ (`BPT.tex:108`). -/
@[expose] noncomputable def haldaneOccupEq (g n eps mu kT : ℝ) : Prop :=
  (1 - g * n) ^ g * (1 + (1 - g) * n) ^ (1 - g) = n * Real.exp ((eps - mu) / kT)

/-- Implicit equation for the auxiliary function $\rho_i(\zeta)$ in Haldane-Wu statistics
(`BPT.tex:118`). -/
@[expose] noncomputable def haldaneRhoEq (g rho zeta : ℝ) : Prop :=
  rho ^ g * (1 + rho) ^ (1 - g) = zeta

theorem haldaneRhoEq_def (g rho zeta : ℝ) :
    haldaneRhoEq g rho zeta ↔ rho ^ g * (1 + rho) ^ (1 - g) = zeta :=
  Iff.rfl

/-- Equivalence between Haldane's occupation equation (`BPT.tex:108`) and the auxiliary $\rho_i$
equation (`BPT.tex:118`) under $n_i = (\rho_i + g)^{-1}$ and $\zeta = \exp((\epsilon_i - \mu)/(kT))$
(`BPT.tex:112-119`). -/
theorem haldaneOccupEq_iff_haldaneRhoEq {g rho eps mu kT : ℝ}
    (hrho : 0 < rho) (hrho1 : 0 < 1 + rho) (hrhog : 0 < rho + g) :
    haldaneOccupEq g (1 / (rho + g)) eps mu kT ↔
      haldaneRhoEq g rho (Real.exp ((eps - mu) / kT)) := by
  rw [haldaneOccupEq, haldaneRhoEq]
  have h1 : 1 - g * (1 / (rho + g)) = rho / (rho + g) := by field_simp [hrhog.ne']; ring
  have h2 : 1 + (1 - g) * (1 / (rho + g)) = (1 + rho) / (rho + g) := by
    field_simp [hrhog.ne']; ring
  rw [h1, h2, Real.div_rpow hrho.le hrhog.le, Real.div_rpow hrho1.le hrhog.le]
  have hp : (rho + g) ^ g * (rho + g) ^ (1 - g) = rho + g := by
    rw [← Real.rpow_add hrhog]; simp
  rw [div_mul_div_comm, hp, one_div_mul_eq_div, div_left_inj₀ hrhog.ne']

/-- Explicit solution $\rho_i = \zeta - 1$ at $g = 0$ (`BPT.tex:183`). -/
theorem haldaneRhoEq_zero_iff {rho zeta : ℝ} :
    haldaneRhoEq 0 rho zeta ↔ rho = zeta - 1 := by
  rw [haldaneRhoEq]
  simp only [sub_zero, Real.rpow_zero, Real.rpow_one, one_mul]
  constructor <;> intro h <;> linarith

/-- Explicit solution $\rho_i = \zeta$ at $g = 1$ (`BPT.tex:183`). -/
theorem haldaneRhoEq_one_iff {rho zeta : ℝ} :
    haldaneRhoEq 1 rho zeta ↔ rho = zeta := by
  rw [haldaneRhoEq]
  simp only [sub_self, Real.rpow_zero, Real.rpow_one, mul_one]

/-- Existence and uniqueness of $\rho_i(\zeta) > 0$ solving `haldaneRhoEq g rho zeta` for
$0 < g \le 1$ and $\zeta > 0$ (`BPT.tex:118`). -/
theorem existsUnique_haldaneRho {g zeta : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) (hzeta : 0 < zeta) :
    ∃! rho : ℝ, 0 < rho ∧ haldaneRhoEq g rho zeta := by
  have hlog : ∀ {r : ℝ}, 0 < r → (haldaneRhoEq g r zeta ↔
      g * Real.log r + (1 - g) * Real.log (1 + r) = Real.log zeta) := fun {r} hr ↦ by
    have hp1 : 0 < r ^ g := Real.rpow_pos_of_pos hr g
    have hp2 : 0 < (1 + r) ^ (1 - g) := Real.rpow_pos_of_pos (by linarith) (1 - g)
    rw [haldaneRhoEq, ← Real.log_injOn_pos.eq_iff (mul_pos hp1 hp2) hzeta,
      Real.log_mul hp1.ne' hp2.ne', Real.log_rpow hr, Real.log_rpow (by linarith)]
  let phi : ℝ → ℝ := fun r ↦ g * Real.log r + (1 - g) * Real.log (1 + r)
  have hstrict : StrictMonoOn phi (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hm1 := mul_lt_mul_of_pos_left (Real.log_lt_log hx0 hxy) hg0
    have hm2 := mul_le_mul_of_nonneg_left
      (Real.log_le_log (show 0 < 1 + x by linarith) (show 1 + x ≤ 1 + y by linarith))
      (by linarith : 0 ≤ 1 - g)
    dsimp only [phi]; linarith
  have hcont : ContinuousOn phi (Set.Ioi 0) :=
    ContinuousOn.add (continuousOn_const.mul (continuousOn_id.log fun x hx ↦ ne_of_gt hx))
      (continuousOn_const.mul
        ((continuous_const.add continuous_id : Continuous fun r : ℝ ↦ 1 + r).continuousOn.log
          fun x hx ↦ ne_of_gt (by dsimp; linarith [Set.mem_Ioi.mp hx])))
  let cL : ℝ := (Real.log zeta - (1 - g) * Real.log 2) / g
  let rL : ℝ := min 1 (Real.exp cL)
  have hrL : 0 < rL := lt_min zero_lt_one (Real.exp_pos cL)
  have hlow : phi rL ≤ Real.log zeta := by
    have hrL1 : 0 < 1 + rL := by linarith
    have hm1 := mul_le_mul_of_nonneg_left
      (Real.log_le_log hrL1 (show 1 + rL ≤ 2 by linarith [min_le_left (1 : ℝ) (Real.exp cL)]))
      (by linarith : 0 ≤ 1 - g)
    have hl : Real.log rL ≤ cL := by
      rw [← Real.log_exp cL]; exact Real.log_le_log hrL (min_le_right _ _)
    have hm2 : g * Real.log rL ≤ Real.log zeta - (1 - g) * Real.log 2 :=
      (mul_le_mul_of_nonneg_left hl hg0.le).trans_eq (mul_div_cancel₀ _ hg0.ne')
    dsimp only [phi]; linarith
  let rH : ℝ := max 1 zeta
  have hrH : 0 < rH := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hhigh : Real.log zeta ≤ phi rH := by
    have h1 := Real.log_le_log hzeta (le_max_right (1 : ℝ) zeta)
    have hm := mul_le_mul_of_nonneg_left (Real.log_le_log hrH (show rH ≤ 1 + rH by linarith))
      (by linarith : 0 ≤ 1 - g)
    dsimp only [phi]; linarith
  obtain ⟨rho, hmem, heq⟩ := intermediate_value_Icc ((min_le_left _ _).trans (le_max_left _ _))
    (hcont.mono fun x hx ↦ Set.mem_Ioi.mpr (lt_of_lt_of_le hrL hx.1)) ⟨hlow, hhigh⟩
  have hpos : 0 < rho := lt_of_lt_of_le hrL hmem.1
  exact ⟨rho, ⟨hpos, (hlog hpos).mpr heq⟩, fun r' ⟨hr', hr'eq⟩ ↦
    hstrict.injOn (Set.mem_Ioi.mpr hr') (Set.mem_Ioi.mpr hpos)
      (((hlog hr').mp hr'eq).trans heq.symm)⟩

/-- At $g = 0$ and $\zeta > 1$, the unique positive solution to `haldaneRhoEq 0 rho zeta` is
$\rho = \zeta - 1$ (`BPT.tex:183`). -/
theorem existsUnique_haldaneRho_zero {zeta : ℝ} (hzeta : 1 < zeta) :
    ∃! rho : ℝ, 0 < rho ∧ haldaneRhoEq 0 rho zeta :=
  ⟨zeta - 1, ⟨by linarith, haldaneRhoEq_zero_iff.mpr rfl⟩,
    fun _ ⟨_, h⟩ ↦ haldaneRhoEq_zero_iff.mp h⟩

/-- Existence and uniqueness of $n_i(g) \in (0, g^{-1})$ solving Haldane's occupation equation
`haldaneOccupEq` for $0 < g \le 1$ (`BPT.tex:108-118`). -/
theorem existsUnique_haldaneOccup {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) (eps mu kT : ℝ) :
    ∃! n : ℝ, n ∈ Set.Ioo 0 g⁻¹ ∧ haldaneOccupEq g n eps mu kT := by
  obtain ⟨rho, ⟨hrho, heq⟩, huniq⟩ :=
    existsUnique_haldaneRho hg0 hg1 (Real.exp_pos ((eps - mu) / kT))
  have hrhog : 0 < rho + g := by linarith
  refine ⟨1 / (rho + g), ⟨⟨one_div_pos.mpr hrhog,
    by rw [one_div]; exact (inv_lt_inv₀ hrhog hg0).mpr (by linarith)⟩,
    (haldaneOccupEq_iff_haldaneRhoEq hrho (by linarith) hrhog).mpr heq⟩, ?_⟩
  rintro n ⟨⟨hn0, hng⟩, hn_eq⟩
  have hinv : g < n⁻¹ := by rw [← inv_inv g]; exact (inv_lt_inv₀ (inv_pos.mpr hg0) hn0).mpr hng
  have h1n : 1 / (n⁻¹ - g + g) = n := by rw [sub_add_cancel, one_div, inv_inv]
  rw [← h1n, huniq (n⁻¹ - g) ⟨sub_pos.mpr hinv, by
    rw [← haldaneOccupEq_iff_haldaneRhoEq (sub_pos.mpr hinv) (by linarith) (by linarith), h1n]
    exact hn_eq⟩]

/-- At $g = 0$ with $(\epsilon - \mu) / (kT) > 0$, there is a unique $n > 0$ solving
`haldaneOccupEq 0 n eps mu kT` (`BPT.tex:108,183`). -/
theorem existsUnique_haldaneOccup_zero {eps mu kT : ℝ} (h : 0 < (eps - mu) / kT) :
    ∃! n : ℝ, 0 < n ∧ haldaneOccupEq 0 n eps mu kT := by
  obtain ⟨rho, ⟨hrho, heq⟩, huniq⟩ := existsUnique_haldaneRho_zero (Real.one_lt_exp_iff.mpr h)
  refine ⟨1 / (rho + 0), ⟨one_div_pos.mpr (by linarith),
    (haldaneOccupEq_iff_haldaneRhoEq hrho (by linarith) (by linarith)).mpr heq⟩, ?_⟩
  rintro n ⟨hn0, hn_eq⟩
  have h1n : 1 / (n⁻¹ + 0) = n := by rw [add_zero, one_div, inv_inv]
  rw [← h1n, huniq n⁻¹ ⟨inv_pos.mpr hn0, by
    rw [← haldaneOccupEq_iff_haldaneRhoEq (inv_pos.mpr hn0) (by linarith [inv_pos.mpr hn0])
      (by linarith [inv_pos.mpr hn0]), h1n]
    exact hn_eq⟩]

/-! ### Section 3: Haldane-Inspired $\alpha$-Statistics -/

/-- Generalized single-level configuration weight $W_i(\alpha) = W_i^B (W_i^F / W_i^B)^\alpha$
(`BPT.tex:133`). -/
@[expose] noncomputable def alphaWeight (alpha : ℝ) (N G : ℕ) : ℝ :=
  (boseWeight N G : ℝ) * ((fermiWeight N G : ℝ) / (boseWeight N G : ℝ)) ^ alpha

/-- Exact factorial expression for the fermionic-to-bosonic configuration ratio
$W_i^F / W_i^B = \frac{G_i [(G_i - 1)!]^2}{(G_i - N_i)! (N_i + G_i - 1)!}$ (`BPT.tex:139`). -/
theorem fermiWeight_div_boseWeight {N G : ℕ} (hG : 1 ≤ G) (hNG : N ≤ G) :
    (fermiWeight N G : ℝ) / (boseWeight N G : ℝ) =
      ((G : ℝ) * ((Nat.factorial (G - 1) : ℝ) ^ 2)) /
        ((Nat.factorial (G - N) : ℝ) * (Nat.factorial (N + G - 1) : ℝ)) := by
  have hB : (0 : ℝ) < (boseWeight N G : ℝ) := Nat.cast_pos.mpr (boseWeight_pos hG)
  have hF_fac : (fermiWeight N G : ℝ) * ((Nat.factorial N : ℝ) * (Nat.factorial (G - N) : ℝ)) =
      (Nat.factorial G : ℝ) := by exact_mod_cast fermiWeight_mul_factorial hNG
  have hB_fac : (boseWeight N G : ℝ) * ((Nat.factorial N : ℝ) * (Nat.factorial (G - 1) : ℝ)) =
      (Nat.factorial (N + G - 1) : ℝ) := by exact_mod_cast boseWeight_mul_factorial hG
  have hG_fac : (Nat.factorial G : ℝ) = (G : ℝ) * (Nat.factorial (G - 1) : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : G ≠ 0); simp [Nat.factorial_succ]
  rw [div_eq_div_iff hB.ne' (by positivity)]
  calc (fermiWeight N G : ℝ) * ((Nat.factorial (G - N) : ℝ) * (Nat.factorial (N + G - 1) : ℝ)) =
      ((fermiWeight N G : ℝ) * ((Nat.factorial N : ℝ) * (Nat.factorial (G - N) : ℝ))) *
        ((boseWeight N G : ℝ) * (Nat.factorial (G - 1) : ℝ)) := by rw [← hB_fac]; ring
    _ = (G : ℝ) * (Nat.factorial (G - 1) : ℝ) ^ 2 * (boseWeight N G : ℝ) := by
      rw [hF_fac, hG_fac]; ring

/-- Symmetric power form $W_i(\alpha) = (W_i^B)^{1 - \alpha} (W_i^F)^\alpha$ (`BPT.tex:144`). -/
theorem alphaWeight_eq_rpow (alpha : ℝ) {N G : ℕ} (hG : 1 ≤ G) :
    alphaWeight alpha N G =
      (boseWeight N G : ℝ) ^ (1 - alpha) * (fermiWeight N G : ℝ) ^ alpha := by
  have hB : (0 : ℝ) < (boseWeight N G : ℝ) := Nat.cast_pos.mpr (boseWeight_pos hG)
  rw [alphaWeight, Real.div_rpow (Nat.cast_nonneg _) hB.le, Real.rpow_sub hB, Real.rpow_one]; ring

/-- At $\alpha = 0$, $W_i(0) = W_i^B$ (`BPT.tex:131,137`). -/
@[simp]
theorem alphaWeight_zero (N G : ℕ) : alphaWeight 0 N G = (boseWeight N G : ℝ) := by
  simp [alphaWeight]

/-- At $\alpha = 1$, $W_i(1) = W_i^F$ whenever $G \ge 1$ (`BPT.tex:131,137`). -/
@[simp]
theorem alphaWeight_one {N G : ℕ} (hG : 1 ≤ G) : alphaWeight 1 N G = (fermiWeight N G : ℝ) := by
  rw [alphaWeight, Real.rpow_one,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr (boseWeight_pos hG)).ne']

private theorem fermiWeight_lt_boseWeight {N G : ℕ} (hN : 2 ≤ N) (hNG : N < G) :
    fermiWeight N G < boseWeight N G := by
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have h1 : G.choose (N' + 1) < (G + 1).choose (N' + 1) := by
    rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
    have hpos : 0 < G.choose N' := Nat.choose_pos (by omega)
    omega
  exact lt_of_lt_of_le h1 (Nat.choose_le_choose (N' + 1) (by omega))

private theorem fermiWeight_le_boseWeight {N G : ℕ} (hG : 1 ≤ G) (hNG : N ≤ G) :
    fermiWeight N G ≤ boseWeight N G := by
  rcases eq_or_lt_of_le hNG with rfl | hlt
  · rw [fermiWeight, Nat.choose_self]; exact boseWeight_pos hG
  · rcases lt_trichotomy N 1 with hN0 | rfl | hN2
    · obtain rfl : N = 0 := by omega
      simp [fermiWeight, boseWeight]
    · simp [fermiWeight, boseWeight]
    · exact (fermiWeight_lt_boseWeight hN2 hlt).le

/-- In the hyperbosonic regime $\alpha < 0$ with $2 \le N < G$, the statistical weight strictly
exceeds the Bose-Einstein weight: $W_i(\alpha) > W_i^B$ (`BPT.tex:539`). -/
theorem hyperbosonic_weight_gt_bose {alpha : ℝ} (halpha : alpha < 0) {N G : ℕ}
    (hN : 2 ≤ N) (hNG : N < G) :
    (boseWeight N G : ℝ) < alphaWeight alpha N G := by
  have hB : (0 : ℝ) < (boseWeight N G : ℝ) := Nat.cast_pos.mpr (boseWeight_pos (by omega))
  have hF : (0 : ℝ) < (fermiWeight N G : ℝ) := Nat.cast_pos.mpr (fermiWeight_pos (by omega))
  have hr : (fermiWeight N G : ℝ) / (boseWeight N G : ℝ) < 1 :=
    (div_lt_one hB).mpr (Nat.cast_lt.mpr (fermiWeight_lt_boseWeight hN hNG))
  have hrpow := Real.one_lt_rpow_of_pos_of_lt_one_of_neg (div_pos hF hB) hr halpha
  rw [alphaWeight]; nlinarith

/-- For $\alpha \ge 0$ and $1 \le G$, $N \le G$, the interpolating weight never exceeds the
bosonic weight: $W_i(\alpha) \le W_i^B$ (`BPT.tex:539`). -/
theorem alphaWeight_le_boseWeight {alpha : ℝ} (halpha : 0 ≤ alpha) {N G : ℕ}
    (hG : 1 ≤ G) (hNG : N ≤ G) :
    alphaWeight alpha N G ≤ (boseWeight N G : ℝ) := by
  have hB : (0 : ℝ) < (boseWeight N G : ℝ) := Nat.cast_pos.mpr (boseWeight_pos hG)
  have hr : (fermiWeight N G : ℝ) / (boseWeight N G : ℝ) ≤ 1 :=
    (div_le_one hB).mpr (Nat.cast_le.mpr (fermiWeight_le_boseWeight hG hNG))
  rw [alphaWeight]
  exact mul_le_of_le_one_right hB.le
    (Real.rpow_le_one (div_nonneg (Nat.cast_nonneg _) hB.le) hr halpha)

/-- In the interpolating regime $\alpha > 0$ with $2 \le N < G$, the statistical weight is
strictly smaller than the Bose-Einstein weight: $W_i(\alpha) < W_i^B$ (`BPT.tex:539`). -/
theorem alphaWeight_lt_boseWeight_of_pos {alpha : ℝ} (halpha : 0 < alpha) {N G : ℕ}
    (hN : 2 ≤ N) (hNG : N < G) :
    alphaWeight alpha N G < (boseWeight N G : ℝ) := by
  have hB : (0 : ℝ) < (boseWeight N G : ℝ) := Nat.cast_pos.mpr (boseWeight_pos (by omega))
  have hr : (fermiWeight N G : ℝ) / (boseWeight N G : ℝ) < 1 :=
    (div_lt_one hB).mpr (Nat.cast_lt.mpr (fermiWeight_lt_boseWeight hN hNG))
  rw [alphaWeight]
  exact mul_lt_of_lt_one_right hB
    (Real.rpow_lt_one (div_nonneg (Nat.cast_nonneg _) hB.le) hr halpha)

/-- Affine log-weight interpolation
$\ln W_i(\alpha) = (1 - \alpha) \ln W_i^B + \alpha \ln W_i^F$ (`BPT.tex:144,151`). -/
theorem log_alphaWeight_affine (alpha : ℝ) {N G : ℕ} (hG : 1 ≤ G) (hNG : N ≤ G) :
    Real.log (alphaWeight alpha N G) =
      (1 - alpha) * Real.log (boseWeight N G : ℝ) + alpha * Real.log (fermiWeight N G : ℝ) := by
  have hB : (0 : ℝ) < (boseWeight N G : ℝ) := Nat.cast_pos.mpr (boseWeight_pos hG)
  have hF : (0 : ℝ) < (fermiWeight N G : ℝ) := Nat.cast_pos.mpr (fermiWeight_pos hNG)
  rw [alphaWeight_eq_rpow alpha hG,
    Real.log_mul (Real.rpow_pos_of_pos hB _).ne' (Real.rpow_pos_of_pos hF _).ne',
    Real.log_rpow hB, Real.log_rpow hF]

/-- Comparison between the $\alpha$-statistics weight and Haldane's exclusion weight at
$\alpha = g = 1/2$, $N = 2$, $G = 4$: $W(1/2) = \sqrt{60} < 63/8 = W_{\mathrm{Haldane}}(1/2)$
(cf. Figure 1, `BPT.tex:147,187`). -/
theorem alphaWeight_half_lt_haldaneWeight_half :
    alphaWeight (1 / 2) 2 4 < haldaneWeight (1 / 2) 2 4 := by
  have hb : boseWeight 2 4 = 10 := by decide
  have hf : fermiWeight 2 4 = 6 := by decide
  have h_alpha : alphaWeight (1 / 2) 2 4 = (60 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [alphaWeight_eq_rpow (1 / 2) (by decide : 1 ≤ 4), hb, hf]
    norm_num only
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h_haldane : haldaneWeight (1 / 2) 2 4 = 63 / 8 := by
    rw [haldaneWeight]; norm_num only
    rw [show (11 : ℝ) / 2 = (7 / 2 + 1) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num)]
    field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 7 / 2)).ne']; norm_num
  have h63 : (63 : ℝ) / 8 = ((63 / 8 : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  rw [h_alpha, h_haldane, h63]
  exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)

/-- Total configuration weight $W(\alpha) = \prod_i W_i(\alpha)$ across energy levels
(`BPT.tex:149`). -/
@[expose] noncomputable def totalAlphaWeight {ι : Type*} [Fintype ι] (alpha : ℝ) (N G : ι → ℕ) :
    ℝ :=
  ∏ i : ι, alphaWeight alpha (N i) (G i)

/-- Additive entropy decomposition $S(\alpha) = k_B \ln W(\alpha) = (1 - \alpha) S_B + \alpha S_F$
(`BPT.tex:151`). -/
theorem totalAlphaEntropy_decomp {ι : Type*} [Fintype ι] (kB alpha : ℝ) (N G : ι → ℕ)
    (hG : ∀ i, 1 ≤ G i) (hNG : ∀ i, N i ≤ G i) :
    boltzmannEntropy kB (totalAlphaWeight alpha N G) =
      (1 - alpha) * boltzmannEntropy kB (∏ i : ι, (boseWeight (N i) (G i) : ℝ)) +
        alpha * boltzmannEntropy kB (∏ i : ι, (fermiWeight (N i) (G i) : ℝ)) := by
  have hW : ∀ i, (alphaWeight alpha (N i) (G i)) ≠ 0 := fun i ↦ by
    rw [alphaWeight_eq_rpow alpha (hG i)]
    exact (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (boseWeight_pos (hG i))) _)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (fermiWeight_pos (hNG i))) _)).ne'
  simp only [boltzmannEntropy, totalAlphaWeight]
  rw [Real.log_prod (fun i _ ↦ hW i),
    Real.log_prod (fun i _ ↦ (Nat.cast_pos.mpr (boseWeight_pos (hG i))).ne'),
    Real.log_prod (fun i _ ↦ (Nat.cast_pos.mpr (fermiWeight_pos (hNG i))).ne')]
  simp_rw [fun i ↦ log_alphaWeight_affine alpha (hG i) (hNG i),
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Single-level Stirling approximation of $\ln W_i(\alpha)$ (`BPT.tex:160-163`, with the
$N_i$-independent fermionic term $+\alpha G_i \ln G_i$ restored). -/
@[expose] noncomputable def stirlingLogWeight (alpha N G : ℝ) : ℝ :=
  (1 - alpha) * ((N + G - 1) * Real.log (N + G - 1) - (G - 1) * Real.log (G - 1)) +
    alpha * (G * Real.log G - (G - N) * Real.log (G - N)) - N * Real.log N

/-- Printed single-level expression in Eq. (15) of `BPT.tex:160-163`, which omits the
$N_i$-independent fermionic term $+\alpha G_i \ln G_i$. -/
@[expose] noncomputable def paperEq15LogWeight (alpha N G : ℝ) : ℝ :=
  (1 - alpha) * ((N + G - 1) * Real.log (N + G - 1) - (G - 1) * Real.log (G - 1)) +
    alpha * (-(G - N) * Real.log (G - N)) - N * Real.log N

/-- Counterexample to the printed Eq. (15) of `BPT.tex:160-163`: at $\alpha = 1, N = 1, G = 3$,
the exact statistical weight is $W(1) = \binom{3}{1} = 3$ with $\ln W(1) = \ln 3 > 0$,
`stirlingLogWeight 1 1 3 = 3 \ln 3 - 2 \ln 2 > 0`, whereas `paperEq15LogWeight 1 1 3 = -2 \ln 2 < 0`
differs by the omitted constant $+\alpha G \ln G = 3 \ln 3$. -/
theorem paper_eq15_counterexample :
    alphaWeight 1 1 3 = 3 ∧
      stirlingLogWeight 1 1 3 = 3 * Real.log 3 - 2 * Real.log 2 ∧
      paperEq15LogWeight 1 1 3 = -2 * Real.log 2 ∧
      paperEq15LogWeight 1 1 3 < 0 ∧
      0 < Real.log (alphaWeight 1 1 3) := by
  have hw : alphaWeight 1 1 3 = 3 := by
    rw [alphaWeight_one (by decide : 1 ≤ 3)]; simp [fermiWeight]
  refine ⟨hw, ?_, ?_, ?_, ?_⟩
  · simp only [stirlingLogWeight]; norm_num [Real.log_one]
  · simp only [paperEq15LogWeight]; norm_num [Real.log_one]
  · simp only [paperEq15LogWeight]; norm_num [Real.log_one]; exact Real.log_pos (by norm_num)
  · rw [hw]; exact Real.log_pos (by norm_num)

/-- Per-state thermodynamic-limit entropy functional $s_\alpha(n)$ for occupation fraction
$n = N_i / G_i \in (0, 1)$ (`BPT.tex:160-170`). -/
@[expose] noncomputable def stirlingPerStateEntropy (alpha n : ℝ) : ℝ :=
  (1 - alpha) * ((1 + n) * Real.log (1 + n) - n * Real.log n) +
    alpha * (-(1 - n) * Real.log (1 - n) - n * Real.log n)

private theorem hasDerivAt_add_mul_log (d x : ℝ) (hx : 0 < x + d) :
    HasDerivAt (fun t : ℝ ↦ (t + d) * Real.log (t + d)) (Real.log (x + d) + 1) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t + d) 1 x :=
    ((hasDerivAt_id x).add_const d).congr_deriv (by norm_num)
  refine (hlin.mul (hlin.log hx.ne')).congr_deriv ?_
  rw [one_mul, mul_one_div_cancel hx.ne']

private theorem hasDerivAt_sub_mul_log (a x : ℝ) (hx : 0 < a - x) :
    HasDerivAt (fun t : ℝ ↦ -(a - t) * Real.log (a - t)) (Real.log (a - x) + 1) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a - t) (-1) x :=
    ((hasDerivAt_const x a).sub (hasDerivAt_id x)).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ ↦ -(a - t)) 1 x := h1.neg.congr_deriv (by norm_num)
  refine (h2.mul (h1.log hx.ne')).congr_deriv ?_
  field_simp [hx.ne']

/-- Exact derivative of the single-level Stirling log-weight with respect to $N$
(`BPT.tex:160-168`). -/
theorem hasDerivAt_stirlingLogWeight {alpha N G : ℝ}
    (hN : 0 < N) (hGN : 0 < G - N) (hNG1 : 0 < N + G - 1) :
    HasDerivAt (fun x ↦ stirlingLogWeight alpha x G)
      ((1 - alpha) * Real.log (N + G - 1) + alpha * Real.log (G - N) - Real.log N) N := by
  have hd1 := hasDerivAt_add_mul_log (G - 1) N (by linarith)
  have hd2 := hasDerivAt_sub_mul_log G N hGN
  have hd3 := hasDerivAt_add_mul_log 0 N (by linarith)
  have hd := (((hd1.sub_const ((G - 1) * Real.log (G - 1))).const_mul (1 - alpha)).add
    ((hd2.const_add (G * Real.log G)).const_mul alpha)).sub hd3
  have hfun : (fun x : ℝ ↦ stirlingLogWeight alpha x G) = fun x : ℝ ↦
      (1 - alpha) * ((x + (G - 1)) * Real.log (x + (G - 1)) - (G - 1) * Real.log (G - 1)) +
        alpha * (G * Real.log G + -(G - x) * Real.log (G - x)) -
        (x + 0) * Real.log (x + 0) := by
    ext x
    simp only [stirlingLogWeight, show x + (G - 1) = x + G - 1 by ring, add_zero]
    ring
  rw [hfun]
  refine hd.congr_deriv ?_
  rw [show N + (G - 1) = N + G - 1 by ring, add_zero]; ring

/-- Derivative of the per-state entropy functional $s_\alpha(n)$ on $n \in (0, 1)$. -/
theorem hasDerivAt_stirlingPerStateEntropy {alpha n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    HasDerivAt (stirlingPerStateEntropy alpha)
      (Real.log ((1 + n) ^ (1 - alpha) * (1 - n) ^ alpha / n)) n := by
  have h1n : 0 < 1 + n := by linarith
  have h1mn : 0 < 1 - n := by linarith
  have hd1 := hasDerivAt_add_mul_log 1 n (by linarith)
  have hd2 := hasDerivAt_sub_mul_log 1 n h1mn
  have hd3 := hasDerivAt_add_mul_log 0 n (by linarith)
  have hd := ((hd1.sub hd3).const_mul (1 - alpha)).add ((hd2.sub hd3).const_mul alpha)
  have hfun : stirlingPerStateEntropy alpha = fun x : ℝ ↦
      (1 - alpha) * ((x + 1) * Real.log (x + 1) - (x + 0) * Real.log (x + 0)) +
        alpha * (-(1 - x) * Real.log (1 - x) - (x + 0) * Real.log (x + 0)) := by
    ext x
    simp only [stirlingPerStateEntropy, show x + 1 = 1 + x by ring, add_zero]
  rw [hfun]
  refine hd.congr_deriv ?_
  have hnum : 0 < (1 + n) ^ (1 - alpha) * (1 - n) ^ alpha :=
    mul_pos (Real.rpow_pos_of_pos h1n _) (Real.rpow_pos_of_pos h1mn _)
  rw [Real.log_div hnum.ne' hn0.ne', Real.log_mul (Real.rpow_pos_of_pos h1n _).ne'
    (Real.rpow_pos_of_pos h1mn _).ne', Real.log_rpow h1n, Real.log_rpow h1mn,
    show n + (1 : ℝ) = 1 + n by ring, add_zero]
  ring

/-- Generalized $\alpha$-statistics occupation equation
$(1 + n_i)^{1 - \alpha} (1 - n_i)^\alpha = n_i e^{\beta \epsilon_i - \gamma}$
(`BPT.tex:169`). -/
@[expose] noncomputable def alphaOccupEq (alpha n beta eps gamma : ℝ) : Prop :=
  (1 + n) ^ (1 - alpha) * (1 - n) ^ alpha = n * Real.exp (beta * eps - gamma)

/-- Lagrange multiplier stationarity of the thermodynamic-limit entropy functional
$s_\alpha(n) - (\beta \epsilon - \gamma) n$ holds if and only if $n$ satisfies `alphaOccupEq`
(`BPT.tex:167-170`). -/
theorem stirling_lagrange_stationarity_iff {alpha n beta eps gamma : ℝ}
    (hn0 : 0 < n) (hn1 : n < 1) :
    deriv (fun x ↦ stirlingPerStateEntropy alpha x - (beta * eps - gamma) * x) n = 0 ↔
      alphaOccupEq alpha n beta eps gamma := by
  have hnum : 0 < (1 + n) ^ (1 - alpha) * (1 - n) ^ alpha :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)
  have hd : HasDerivAt (fun x ↦ stirlingPerStateEntropy alpha x - (beta * eps - gamma) * x)
      (Real.log ((1 + n) ^ (1 - alpha) * (1 - n) ^ alpha / n) - (beta * eps - gamma)) n :=
    (hasDerivAt_stirlingPerStateEntropy hn0 hn1).sub
      (by simpa using (hasDerivAt_id n).const_mul (beta * eps - gamma))
  rw [hd.deriv, sub_eq_zero, alphaOccupEq]
  constructor
  · intro hlog
    have hexp := congrArg Real.exp hlog
    rw [Real.exp_log (div_pos hnum hn0), div_eq_iff hn0.ne'] at hexp
    linarith [mul_comm (Real.exp (beta * eps - gamma)) n]
  · intro heq
    have hdiv : (1 + n) ^ (1 - alpha) * (1 - n) ^ alpha / n = Real.exp (beta * eps - gamma) := by
      rw [div_eq_iff hn0.ne']; linarith [mul_comm n (Real.exp (beta * eps - gamma))]
    rw [hdiv, Real.log_exp]

/-- Thermodynamic-limit convergence of the finite-size Stirling log-weight derivative at $N = n G$:
as $G \to \infty$, $(1 - \alpha)\ln(n G + G - 1) + \alpha\ln(G - n G) - \ln(n G)$ converges to
$s_\alpha'(n)$ (`BPT.tex:167-170`). -/
theorem stirling_limit_deriv_eq (alpha : ℝ) {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    Filter.Tendsto
      (fun G : ℝ ↦
        (1 - alpha) * Real.log (n * G + G - 1) + alpha * Real.log (G - n * G) -
          Real.log (n * G))
      Filter.atTop
      (nhds (deriv (stirlingPerStateEntropy alpha) n)) := by
  have h1n : 0 < 1 + n := by linarith
  have h1mn : 0 < 1 - n := by linarith
  have hnum : 0 < (1 + n) ^ (1 - alpha) * (1 - n) ^ alpha :=
    mul_pos (Real.rpow_pos_of_pos h1n _) (Real.rpow_pos_of_pos h1mn _)
  rw [(hasDerivAt_stirlingPerStateEntropy hn0 hn1).deriv, Real.log_div hnum.ne' hn0.ne',
    Real.log_mul (Real.rpow_pos_of_pos h1n _).ne' (Real.rpow_pos_of_pos h1mn _).ne',
    Real.log_rpow h1n, Real.log_rpow h1mn]
  have hev : (fun G : ℝ ↦ (1 - alpha) * Real.log (n * G + G - 1) +
      alpha * Real.log (G - n * G) - Real.log (n * G)) =ᶠ[Filter.atTop]
      fun G : ℝ ↦ (1 - alpha) * Real.log (1 + n - G⁻¹) +
        alpha * Real.log (1 - n) - Real.log n := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with G hG
    have hG0 : 0 < G := lt_of_lt_of_le zero_lt_one hG
    have harg : 0 < 1 + n - G⁻¹ := by linarith [inv_le_one_of_one_le₀ hG]
    rw [show n * G + G - 1 = G * (1 + n - G⁻¹) by field_simp [hG0.ne']; ring,
      show G - n * G = G * (1 - n) by ring, show n * G = G * n by ring,
      Real.log_mul hG0.ne' harg.ne', Real.log_mul hG0.ne' h1mn.ne', Real.log_mul hG0.ne' hn0.ne']
    ring
  refine Filter.Tendsto.congr' hev.symm ?_
  have ht1 : Filter.Tendsto (fun G : ℝ ↦ 1 + n - G⁻¹) Filter.atTop (nhds (1 + n)) := by
    simpa using (tendsto_const_nhds (x := 1 + n)).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
  exact ((tendsto_const_nhds.mul ((Real.continuousAt_log h1n.ne').tendsto.comp ht1)).add
    tendsto_const_nhds).sub tendsto_const_nhds

/-- At $\alpha = 0$, the occupation equation reduces to the Bose-Einstein distribution
$n_i = (e^{\beta \epsilon_i - \gamma} - 1)^{-1}$ (`BPT.tex:173`). -/
theorem alphaOccupEq_zero_iff {n beta eps gamma : ℝ} (hn : n ≠ 0) :
    alphaOccupEq 0 n beta eps gamma ↔ n = (Real.exp (beta * eps - gamma) - 1)⁻¹ := by
  rw [alphaOccupEq]
  simp only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
  constructor
  · intro h
    have hexp : Real.exp (beta * eps - gamma) - 1 ≠ 0 := fun h0 ↦ by
      have : Real.exp (beta * eps - gamma) = 1 := sub_eq_zero.mp h0
      rw [this, mul_one] at h; linarith
    field_simp [hexp]; linarith
  · intro h
    have hexp : Real.exp (beta * eps - gamma) - 1 ≠ 0 :=
      fun h0 ↦ by rw [h0, inv_zero] at h; exact hn h
    rw [h]; field_simp [hexp]; ring

/-- At $\alpha = 1$, the occupation equation reduces to the Fermi-Dirac distribution
$n_i = (e^{\beta \epsilon_i - \gamma} + 1)^{-1}$ (`BPT.tex:173`). -/
theorem alphaOccupEq_one_iff {n beta eps gamma : ℝ} :
    alphaOccupEq 1 n beta eps gamma ↔ n = (Real.exp (beta * eps - gamma) + 1)⁻¹ := by
  rw [alphaOccupEq]
  simp only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
  have hexp : 0 < Real.exp (beta * eps - gamma) + 1 := by positivity
  constructor
  · intro h; field_simp [hexp.ne']; linarith
  · intro h; rw [h]; field_simp [hexp.ne']; ring

/-- Transcendental equation
$(u_i + \alpha + 1)^{1 - \alpha} (u_i + \alpha - 1)^\alpha = z^{-1} e^{\beta \epsilon_i}$
for the auxiliary function $u_i$ defined by $n_i(\alpha) = (u_i + \alpha)^{-1}$
(`BPT.tex:175-180`). -/
@[expose] noncomputable def alphaAuxEq (alpha u beta eps z : ℝ) : Prop :=
  (u + alpha + 1) ^ (1 - alpha) * (u + alpha - 1) ^ alpha = z⁻¹ * Real.exp (beta * eps)

theorem alphaAuxEq_def (alpha u beta eps z : ℝ) :
    alphaAuxEq alpha u beta eps z ↔
      (u + alpha + 1) ^ (1 - alpha) * (u + alpha - 1) ^ alpha = z⁻¹ * Real.exp (beta * eps) :=
  Iff.rfl

/-- Equivalence between `alphaOccupEq` and `alphaAuxEq` under $n_i(\alpha) = (u_i + \alpha)^{-1}$
and fugacity $z = e^\gamma$ (`BPT.tex:175-181`). -/
theorem alphaOccupEq_iff_alphaAuxEq {alpha u beta eps gamma : ℝ}
    (hu_pos : 0 < u + alpha) (hu_p1 : 0 < u + alpha + 1) (hu_m1 : 0 < u + alpha - 1) :
    alphaOccupEq alpha (1 / (u + alpha)) beta eps gamma ↔
      alphaAuxEq alpha u beta eps (Real.exp gamma) := by
  rw [alphaOccupEq, alphaAuxEq]
  have h1 : 1 + 1 / (u + alpha) = (u + alpha + 1) / (u + alpha) := by field_simp [hu_pos.ne']
  have h2 : 1 - 1 / (u + alpha) = (u + alpha - 1) / (u + alpha) := by field_simp [hu_pos.ne']
  rw [h1, h2, Real.div_rpow hu_p1.le hu_pos.le, Real.div_rpow hu_m1.le hu_pos.le]
  have hp : (u + alpha) ^ (1 - alpha) * (u + alpha) ^ alpha = u + alpha := by
    rw [← Real.rpow_add hu_pos]; simp
  have h_rhs : 1 / (u + alpha) * Real.exp (beta * eps - gamma) =
      ((Real.exp gamma)⁻¹ * Real.exp (beta * eps)) / (u + alpha) := by
    rw [Real.exp_sub, div_eq_mul_inv]; ring
  rw [div_mul_div_comm, hp, h_rhs, div_left_inj₀ hu_pos.ne']

/-- Explicit solution $u_i = z^{-1} e^{\beta \epsilon_i} - 1$ at $\alpha = 0$ (`BPT.tex:183`). -/
theorem alphaAuxEq_zero_iff {u beta eps z : ℝ} :
    alphaAuxEq 0 u beta eps z ↔ u = z⁻¹ * Real.exp (beta * eps) - 1 := by
  rw [alphaAuxEq]
  simp only [add_zero, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
  constructor <;> intro h <;> linarith

/-- Explicit solution $u_i = z^{-1} e^{\beta \epsilon_i}$ at $\alpha = 1$ (`BPT.tex:183`). -/
theorem alphaAuxEq_one_iff {u beta eps z : ℝ} :
    alphaAuxEq 1 u beta eps z ↔ u = z⁻¹ * Real.exp (beta * eps) := by
  rw [alphaAuxEq]
  simp only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul, add_sub_cancel_right]

private theorem alphaOccupEq_iff_haldaneRhoEq {alpha v beta eps gamma : ℝ} (hv : 0 < v) :
    alphaOccupEq alpha (1 / (2 * v + 1)) beta eps gamma ↔
      haldaneRhoEq alpha v (Real.exp (beta * eps - gamma) / 2) := by
  have h1 : alphaOccupEq alpha (1 / (2 * v + 1)) beta eps gamma ↔
      alphaAuxEq alpha (2 * v + 1 - alpha) beta eps (Real.exp gamma) := by
    simpa only [show (2 * v + 1 - alpha) + alpha = 2 * v + 1 by ring] using
      alphaOccupEq_iff_alphaAuxEq (alpha := alpha) (u := 2 * v + 1 - alpha)
        (by linarith) (by linarith) (by linarith)
  rw [h1, alphaAuxEq, haldaneRhoEq,
    show 2 * v + 1 - alpha + alpha + 1 = 2 * (1 + v) by ring,
    show 2 * v + 1 - alpha + alpha - 1 = 2 * v by ring,
    Real.mul_rpow (by norm_num) (by linarith), Real.mul_rpow (by norm_num) hv.le]
  have h2pow : (2 : ℝ) ^ (1 - alpha) * (2 : ℝ) ^ alpha = 2 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have h_lhs : (2 : ℝ) ^ (1 - alpha) * (1 + v) ^ (1 - alpha) * ((2 : ℝ) ^ alpha * v ^ alpha) =
      2 * (v ^ alpha * (1 + v) ^ (1 - alpha)) := by
    calc _ = ((2 : ℝ) ^ (1 - alpha) * (2 : ℝ) ^ alpha) *
            (v ^ alpha * (1 + v) ^ (1 - alpha)) := by ring
      _ = 2 * (v ^ alpha * (1 + v) ^ (1 - alpha)) := by rw [h2pow]
  rw [h_lhs, Real.exp_sub]
  constructor <;> intro h <;> [linear_combination (1 / 2 : ℝ) * h; linear_combination 2 * h]

/-- Existence and uniqueness of the $\alpha$-statistics occupation number $n_i(\alpha) \in (0, 1)$
solving `alphaOccupEq` for $0 < \alpha \le 1$ (`BPT.tex:169`). -/
theorem existsUnique_alphaOccup {alpha : ℝ} (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (beta eps gamma : ℝ) :
    ∃! n : ℝ, n ∈ Set.Ioo 0 1 ∧ alphaOccupEq alpha n beta eps gamma := by
  obtain ⟨v, ⟨hv, heq⟩, huniq⟩ :=
    existsUnique_haldaneRho ha0 ha1 (by positivity : 0 < Real.exp (beta * eps - gamma) / 2)
  have h2v1 : 0 < 2 * v + 1 := by linarith
  refine ⟨1 / (2 * v + 1), ⟨⟨one_div_pos.mpr h2v1, (div_lt_one h2v1).mpr (by linarith)⟩,
    (alphaOccupEq_iff_haldaneRhoEq hv).mpr heq⟩, ?_⟩
  rintro n ⟨⟨hn0, hn1⟩, hn_eq⟩
  have hinv_gt : 1 < n⁻¹ := (one_lt_inv₀ hn0).mpr hn1
  have hv' : 0 < (n⁻¹ - 1) / 2 := by linarith
  have h1n : 1 / (2 * ((n⁻¹ - 1) / 2) + 1) = n := by
    rw [show 2 * ((n⁻¹ - 1) / 2) + 1 = n⁻¹ by ring, one_div, inv_inv]
  rw [← h1n, huniq ((n⁻¹ - 1) / 2) ⟨hv', by
    rw [← alphaOccupEq_iff_haldaneRhoEq hv', h1n]; exact hn_eq⟩]

/-- At $\alpha = 0$ with $\beta \epsilon - \gamma > 0$, there is a unique $n > 0$ solving
`alphaOccupEq 0 n beta eps gamma` (`BPT.tex:169,173`). -/
theorem existsUnique_alphaOccup_zero {beta eps gamma : ℝ} (h : 0 < beta * eps - gamma) :
    ∃! n : ℝ, 0 < n ∧ alphaOccupEq 0 n beta eps gamma := by
  have hexp : 1 < Real.exp (beta * eps - gamma) := Real.one_lt_exp_iff.mpr h
  have hpos : 0 < (Real.exp (beta * eps - gamma) - 1)⁻¹ := inv_pos.mpr (by linarith)
  refine ⟨(Real.exp (beta * eps - gamma) - 1)⁻¹,
    ⟨hpos, (alphaOccupEq_zero_iff hpos.ne').mpr rfl⟩,
    fun n ⟨hn0, hn_eq⟩ ↦ (alphaOccupEq_zero_iff hn0.ne').mp hn_eq⟩

/-- Strict anti-monotonicity of the $\alpha$-statistics occupation number $n_i$ with respect to
$\beta \epsilon_i - \gamma$ for $0 \le \alpha \le 1$ (cf. Figure 2, `BPT.tex:194`). -/
theorem alphaOccup_strictAnti {alpha n₁ n₂ beta₁ eps₁ gamma₁ beta₂ eps₂ gamma₂ : ℝ}
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (hn₁ : 0 < n₁) (hn₁' : alpha = 0 ∨ n₁ < 1)
    (hn₂ : 0 < n₂) (hn₂' : alpha = 0 ∨ n₂ < 1)
    (h₁ : alphaOccupEq alpha n₁ beta₁ eps₁ gamma₁)
    (h₂ : alphaOccupEq alpha n₂ beta₂ eps₂ gamma₂)
    (hlt : beta₁ * eps₁ - gamma₁ < beta₂ * eps₂ - gamma₂) :
    n₂ < n₁ := by
  by_contra! hle
  rcases eq_or_lt_of_le hle with rfl | hn_lt
  · rw [alphaOccupEq] at h₁ h₂
    linarith [Real.exp_injective (mul_left_cancel₀ hn₁.ne' (h₁.symm.trans h₂))]
  · have hexp_lt := Real.exp_lt_exp.mpr hlt
    have hinv : n₂⁻¹ < n₁⁻¹ := (inv_lt_inv₀ hn₂ hn₁).mpr hn_lt
    rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · rw [alphaOccupEq] at h₁ h₂
      simp only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one] at h₁ h₂
      have he1 : Real.exp (beta₁ * eps₁ - gamma₁) = n₁⁻¹ + 1 := by field_simp [hn₁.ne']; linarith
      have he2 : Real.exp (beta₂ * eps₂ - gamma₂) = n₂⁻¹ + 1 := by field_simp [hn₂.ne']; linarith
      linarith
    · have hn1_lt := hn₁'.resolve_left ha_pos.ne'
      have hn2_lt := hn₂'.resolve_left ha_pos.ne'
      have hratio : ∀ {n : ℝ}, 0 < n → n < 1 → ((1 + n) ^ (1 - alpha) * (1 - n) ^ alpha) / n =
          (n⁻¹ + 1) ^ (1 - alpha) * (n⁻¹ - 1) ^ alpha := fun {n} hn0 _ ↦ by
        rw [show n⁻¹ + 1 = (1 + n) / n by field_simp [hn0.ne'],
          show n⁻¹ - 1 = (1 - n) / n by field_simp [hn0.ne'],
          Real.div_rpow (by linarith) hn0.le, Real.div_rpow (by linarith) hn0.le]
        have hp : n ^ (1 - alpha) * n ^ alpha = n := by rw [← Real.rpow_add hn0]; simp
        rw [div_mul_div_comm, hp]
      have he1 : Real.exp (beta₁ * eps₁ - gamma₁) =
          (n₁⁻¹ + 1) ^ (1 - alpha) * (n₁⁻¹ - 1) ^ alpha := by
        rw [← hratio hn₁ hn1_lt, h₁, mul_div_cancel_left₀ _ hn₁.ne']
      have he2 : Real.exp (beta₂ * eps₂ - gamma₂) =
          (n₂⁻¹ + 1) ^ (1 - alpha) * (n₂⁻¹ - 1) ^ alpha := by
        rw [← hratio hn₂ hn2_lt, h₂, mul_div_cancel_left₀ _ hn₂.ne']
      have h1_lt : 1 < n₂⁻¹ := (one_lt_inv₀ hn₂).mpr hn2_lt
      have hp1 : (n₂⁻¹ + 1) ^ (1 - alpha) ≤ (n₁⁻¹ + 1) ^ (1 - alpha) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      have hp2 : (n₂⁻¹ - 1) ^ alpha < (n₁⁻¹ - 1) ^ alpha :=
        Real.rpow_lt_rpow (by linarith) (by linarith) ha_pos
      have hprod := mul_lt_mul_of_nonneg_of_pos' hp1 hp2 (by positivity) (by positivity)
      linarith

/-- Unconditional non-degenerate joint witness instantiating `haldaneOccupEq_iff_haldaneRhoEq`,
`totalAlphaEntropy_decomp` (with non-constant `N, G` on `Fin 2`),
`stirling_lagrange_stationarity_iff`, and `alphaOccupEq_iff_alphaAuxEq` simultaneously. -/
theorem weightsAndDistributions_nonvacuity_witness :
    ∃ (g rho epsH mu kT kB alpha u beta epsA gamma : ℝ) (N G : Fin 2 → ℕ),
      0 < rho ∧ 0 < 1 + rho ∧ 0 < rho + g ∧
      haldaneOccupEq g (1 / (rho + g)) epsH mu kT ∧
      haldaneRhoEq g rho (Real.exp ((epsH - mu) / kT)) ∧
      N 0 ≠ N 1 ∧ G 0 ≠ G 1 ∧
      (∀ i, 1 ≤ G i) ∧ (∀ i, N i ≤ G i) ∧
      boltzmannEntropy kB (totalAlphaWeight alpha N G) =
        (1 - alpha) * boltzmannEntropy kB (∏ i : Fin 2, (boseWeight (N i) (G i) : ℝ)) +
          alpha * boltzmannEntropy kB (∏ i : Fin 2, (fermiWeight (N i) (G i) : ℝ)) ∧
      0 < 1 / (u + alpha) ∧ 1 / (u + alpha) < 1 ∧
      0 < u + alpha ∧ 0 < u + alpha + 1 ∧ 0 < u + alpha - 1 ∧
      deriv (fun x ↦ stirlingPerStateEntropy alpha x - (beta * epsA - gamma) * x)
        (1 / (u + alpha)) = 0 ∧
      alphaOccupEq alpha (1 / (u + alpha)) beta epsA gamma ∧
      alphaAuxEq alpha u beta epsA (Real.exp gamma) := by
  let epsH : ℝ := 1 + 2 * Real.log (Real.sqrt 6)
  let epsA : ℝ := (1 + Real.log (Real.sqrt 3)) / 2
  let N : Fin 2 → ℕ := ![1, 2]
  let G : Fin 2 → ℕ := ![3, 4]
  have hrho : haldaneRhoEq (1 / 2) 2 (Real.exp ((epsH - 1) / 2)) := by
    rw [haldaneRhoEq, show (epsH - 1) / 2 = Real.log (Real.sqrt 6) by dsimp [epsH]; ring,
      Real.exp_log (Real.sqrt_pos.mpr (by norm_num)), Real.sqrt_eq_rpow,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hocc : alphaOccupEq (1 / 2) (1 / (3 / 2 + 1 / 2)) 2 epsA 1 := by
    rw [alphaOccupEq, show 2 * epsA - 1 = Real.log (Real.sqrt 3) by dsimp [epsA]; ring,
      Real.exp_log (Real.sqrt_pos.mpr (by norm_num)), Real.sqrt_eq_rpow]
    norm_num only
    rw [← Real.mul_rpow (by norm_num) (by norm_num),
      show (3 : ℝ) / 2 * (1 / 2) = 3 * (1 / 2) ^ 2 by norm_num,
      Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num; ring
  have hG : ∀ i : Fin 2, 1 ≤ G i := Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  have hNG : ∀ i : Fin 2, N i ≤ G i := Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  exact ⟨1 / 2, 2, epsH, 1, 2, 2, 1 / 2, 3 / 2, 2, epsA, 1, N, G,
    by norm_num, by norm_num, by norm_num,
    (haldaneOccupEq_iff_haldaneRhoEq (by norm_num) (by norm_num) (by norm_num)).mpr hrho, hrho,
    by decide, by decide, hG, hNG, totalAlphaEntropy_decomp 2 (1 / 2) N G hG hNG,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    (stirling_lagrange_stationarity_iff (by norm_num) (by norm_num)).mpr hocc, hocc,
    (alphaOccupEq_iff_alphaAuxEq (by norm_num) (by norm_num) (by norm_num)).mp hocc⟩

end Papers.arxiv_2511_02546

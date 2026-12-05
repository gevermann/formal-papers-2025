module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Placke, Grace M. Sommers, Nikolas
   P. Breuckmann, Tibor Rakovszky, Vedika Khemani, "Expansion creates spin-glass order in
   finite-connectivity models: a rigorous and intuitive approach from the theory of LDPC codes",
   arXiv:2507.13342 (v1), https://arxiv.org/abs/2507.13342. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13342.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gibbs Concentration, Classical Bottleneck Theorem, and Typicalization

Formalization of Appendix D.2.1 (Preliminaries) and Appendix D.2.2 (Gibbs State Decomposition) of
Placke et al., "Expansion creates spin-glass order in finite-connectivity models: a rigorous and
intuitive approach from the theory of LDPC codes" (`arXiv:2507.13342v1`), proved under standard
Lean axioms.

## Main declarations

- **Exact Gibbs thermodynamics and microcanonical concentration**:
  `IsFullRank.gibbsPartition_eq`, `IsFullRank.gibbsMeanEnergy_eq`,
  `IsFullRank.gibbsMeanEnergyDensity_eq`, `IsFullRank.gibbsSyndromeEnergy_mgf_eq`,
  `IsFullRank.gibbsSetProb_compl_microcanonicalShell_le`,
  `IsFullRank.gibbsSetProb_microcanonicalShell_ge`,
  `IsFullRank.gibbsSetProb_compl_microcanonicalShell_le_of_fullRank`, `lem_xi_beta_weight`.
- **Atypical subset weight bounds**:
  `sum_gibbsSetProb_le_two_mul_compl_microcanonicalShell`, `lem_atypical_clusters`,
  `sum_atypical_gibbsSetProb_le_of_fullRank`.
- **Classical bottleneck theorem**: `classical_bottleneck_theorem`,
  `classical_bottleneck_hammingBoundary`.
- **Coarse-graining entropy inequality and typicalization**:
  `shannonTerm_sum_le_sum_shannonTerm`, `typicalizePartition`, `typicalizePartition_components`,
  `mem_typicalizePartition_components_iff`, `typicalizePartition_junk`,
  `mem_typicalizePartition_components_isTypical`, `gibbsSetProb_typicalizePartition_junk`,
  `gibbsDecompConfigEntropy_typicalize_le`, `gibbsDecompConfigEntropyDensity_typicalize_le`,
  `lem_gibbs_decomposition_typical`.

## Source correspondence

Corresponds to `main_classical_ldpc_arXiv.tex`
(`arXiv:2507.13342v1`):
- `\label{lem:xi_beta_weight}`: `IsFullRank.gibbsPartition_eq`, `IsFullRank.gibbsMeanEnergy_eq`,
  `IsFullRank.gibbsSetProb_microcanonicalShell_ge`, `lem_xi_beta_weight`.
- `\label{lem:atypical_clusters}`: `lem_atypical_clusters`,
  `sum_atypical_gibbsSetProb_le_of_fullRank`.
- Classical Bottleneck Theorem (Appendix D.2.2): `classical_bottleneck_theorem`,
  `classical_bottleneck_hammingBoundary`.
- `\label{lem:gibbs_decomposition_typical}`: `shannonTerm_sum_le_sum_shannonTerm`,
  `typicalizePartition`, `gibbsDecompConfigEntropy_typicalize_le`,
  `lem_gibbs_decomposition_typical`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_13342

open Finset Filter Function
open scoped Matrix Topology

/-! ### 1. Exact Partition Function, Mean Energy, and Microcanonical Concentration -/

section MicrocanonicalConcentration

variable {m n : ℕ}

private theorem IsFullRank.sum_comp_mulVec {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (h : IsFullRank H) (g : (Fin m → ZMod 2) → ℝ) :
    ∑ x : Fin n → ZMod 2, g (H *ᵥ x) =
      (2 : ℝ) ^ (n - m) * ∑ s : Fin m → ZMod 2, g s := by
  calc
    ∑ x : Fin n → ZMod 2, g (H *ᵥ x)
      = ∑ s : Fin m → ZMod 2,
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ H *ᵥ x = s), g (H *ᵥ x) :=
          (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    _ = ∑ s : Fin m → ZMod 2,
          ∑ _x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ H *ᵥ x = s), g s := by
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
          rw [(Finset.mem_filter.mp hx).2]
    _ = ∑ s : Fin m → ZMod 2, (2 : ℝ) ^ (n - m) * g s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul, h.card_fiber_eq s, Nat.cast_pow, Nat.cast_ofNat]
    _ = (2 : ℝ) ^ (n - m) * ∑ s : Fin m → ZMod 2, g s := (Finset.mul_sum ..).symm

private theorem sum_zmod2_real (f : ZMod 2 → ℝ) : ∑ z : ZMod 2, f z = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private theorem exp_mul_hammingNorm_eq_prod {m : ℕ} (a : ℝ) (s : Fin m → ZMod 2) :
    Real.exp (a * (hammingNorm s : ℝ)) = ∏ i : Fin m, Real.exp (a * ((s i).val : ℝ)) := by
  rw [← TauCeti.sum_val_eq_hammingNorm, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]

private theorem sum_exp_mul_hammingNorm (m : ℕ) (a : ℝ) :
    ∑ s : Fin m → ZMod 2, Real.exp (a * (hammingNorm s : ℝ)) = (1 + Real.exp a) ^ m := by
  simp_rw [exp_mul_hammingNorm_eq_prod]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (z : ZMod 2) ↦ Real.exp (a * (z.val : ℝ))),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, sum_zmod2_real,
    ZMod.val_zero, ZMod.val_one]
  simp

/-- Exact Gibbs partition function `Z = 2 ^ (n - m) * (1 + exp (-β)) ^ m` for a full-rank
`m × n` binary parity-check matrix `H`. -/
theorem IsFullRank.gibbsPartition_eq {H : Matrix (Fin m) (Fin n) (ZMod 2)} (h : IsFullRank H)
    (β : ℝ) :
    gibbsPartition H β = (2 : ℝ) ^ (n - m) * (1 + Real.exp (-β)) ^ m := by
  rw [gibbsPartition_def]
  simp_rw [gibbsWeight_def]
  rw [h.sum_comp_mulVec (fun s ↦ Real.exp (-β * (hammingNorm s : ℝ))), sum_exp_mul_hammingNorm]

/-- Exact Gibbs mean syndrome energy `⟨E⟩_β = m / (1 + exp β)` for a full-rank `m × n` binary
parity-check matrix `H`. -/
theorem IsFullRank.gibbsMeanEnergy_eq {H : Matrix (Fin m) (Fin n) (ZMod 2)} (h : IsFullRank H)
    (β : ℝ) :
    gibbsMeanEnergy H β = (m : ℝ) / (1 + Real.exp β) := by
  rw [gibbsMeanEnergy_def]
  simp_rw [gibbsProb_def, gibbsWeight_def, div_mul_eq_mul_div, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv,
    h.sum_comp_mulVec (fun s ↦ Real.exp (-β * (hammingNorm s : ℝ)) * (hammingNorm s : ℝ)),
    h.gibbsPartition_eq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - m) := by positivity
  rw [mul_div_mul_left _ _ h2pos.ne']
  have hsum :
      ∑ s : Fin m → ZMod 2, Real.exp (-β * (hammingNorm s : ℝ)) * (hammingNorm s : ℝ) =
        ∑ _i : Fin m, Real.exp (-β) * (1 + Real.exp (-β)) ^ (m - 1) := by
    have hsplit : ∀ s : Fin m → ZMod 2,
        Real.exp (-β * (hammingNorm s : ℝ)) * (hammingNorm s : ℝ) =
          ∑ i : Fin m, ∏ j : Fin m,
            if j = i then Real.exp (-β * ((s j).val : ℝ)) * ((s j).val : ℝ)
            else Real.exp (-β * ((s j).val : ℝ)) := by
      intro s
      rw [exp_mul_hammingNorm_eq_prod, ← TauCeti.sum_val_eq_hammingNorm, Nat.cast_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hrest :
          ∏ j ∈ Finset.univ.erase i,
              (if j = i then Real.exp (-β * ((s j).val : ℝ)) * ((s j).val : ℝ)
               else Real.exp (-β * ((s j).val : ℝ))) =
            ∏ j ∈ Finset.univ.erase i, Real.exp (-β * ((s j).val : ℝ)) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      rw [hrest]
      ring
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Fintype.prod_sum (fun j (z : ZMod 2) ↦
        if j = i then Real.exp (-β * (z.val : ℝ)) * (z.val : ℝ)
        else Real.exp (-β * (z.val : ℝ))),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag :
        ∑ z : ZMod 2,
            (if i = i then Real.exp (-β * (z.val : ℝ)) * (z.val : ℝ)
             else Real.exp (-β * (z.val : ℝ))) = Real.exp (-β) := by
      simp only [↓reduceIte]
      rw [sum_zmod2_real, ZMod.val_zero, ZMod.val_one]
      simp
    have hoff :
        ∏ j ∈ Finset.univ.erase i,
            ∑ z : ZMod 2,
              (if j = i then Real.exp (-β * (z.val : ℝ)) * (z.val : ℝ)
               else Real.exp (-β * (z.val : ℝ))) =
          (1 + Real.exp (-β)) ^ (m - 1) := by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          ∑ z : ZMod 2,
              (if j = i then Real.exp (-β * (z.val : ℝ)) * (z.val : ℝ)
               else Real.exp (-β * (z.val : ℝ))) = 1 + Real.exp (-β) := by
        intro j hj
        simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]
        rw [sum_zmod2_real, ZMod.val_zero, ZMod.val_one]
        simp
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [hdiag, hoff]
  rw [hsum, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  have hterm : ∀ _i : Fin m,
      Real.exp (-β) * (1 + Real.exp (-β)) ^ (m - 1) / (1 + Real.exp (-β)) ^ m =
        1 / (1 + Real.exp β) := by
    intro i
    have hm_pos : 1 ≤ m := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    have hpow : (1 + Real.exp (-β)) ^ m = (1 + Real.exp (-β)) * (1 + Real.exp (-β)) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
    have hden1 : 0 < (1 + Real.exp (-β)) ^ (m - 1) := by positivity
    have hden2 : 0 < 1 + Real.exp (-β) := by positivity
    have hden3 : 0 < 1 + Real.exp β := by positivity
    rw [hpow, mul_div_mul_right _ _ hden1.ne', div_eq_div_iff hden2.ne' hden3.ne']
    calc
      Real.exp (-β) * (1 + Real.exp β)
        = Real.exp (-β) + Real.exp (-β) * Real.exp β := by ring
      _ = Real.exp (-β) + 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = 1 * (1 + Real.exp (-β)) := by ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div]

/-- Exact Gibbs mean syndrome energy density `⟨ε⟩_β = (1 - r) / (1 + exp β)` for a full-rank
`m × n` binary parity-check matrix `H`. -/
theorem IsFullRank.gibbsMeanEnergyDensity_eq {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (h : IsFullRank H) (β : ℝ) :
    gibbsMeanEnergyDensity H β = (1 - codeRate m n) / (1 + Real.exp β) := by
  rw [gibbsMeanEnergyDensity_def, h.gibbsMeanEnergy_eq, codeRate_def]
  ring

private theorem bernoulli_mgf_le_exp_nonneg {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t) :
    (1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p)) ≤ Real.exp (t ^ 2 / 8) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · simp only [sub_zero, one_mul, mul_zero, Real.exp_zero, zero_mul, add_zero]
    exact Real.one_le_exp (by positivity)
  rcases eq_or_lt_of_le hp1 with rfl | hp1'
  · simp only [sub_self, zero_mul, mul_zero, Real.exp_zero, one_mul, zero_add]
    exact Real.one_le_exp (by positivity)
  let D : ℝ → ℝ := fun x ↦ (1 - p) + p * Real.exp x
  let q : ℝ → ℝ := fun x ↦ p * Real.exp x / D x
  let φ : ℝ → ℝ := fun x ↦ Real.log (D x) - p * x - x ^ 2 / 8
  let ψ : ℝ → ℝ := fun x ↦ q x - p - x / 4
  have hD_pos : ∀ x : ℝ, 0 < D x := fun x ↦ by
    have h1 : 0 < 1 - p := sub_pos.mpr hp1'
    have h2 : 0 < p * Real.exp x := mul_pos hp0' (Real.exp_pos x)
    dsimp [D]; linarith
  have hD_deriv : ∀ x : ℝ, HasDerivAt D (p * Real.exp x) x := fun x ↦ by
    simpa [D] using ((Real.hasDerivAt_exp x).const_mul p).const_add (1 - p)
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (ψ x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ Real.log (D y)) (q x) x :=
      (hD_deriv x).log (hD_pos x).ne'
    have h2 : HasDerivAt (fun y ↦ p * y) p x := by
      simpa using (hasDerivAt_id x).const_mul p
    have h3 : HasDerivAt (fun y ↦ y ^ 2 / 8) (x / 4) x := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert hsq.div_const 8 using 1
      ring
    exact (h1.sub h2).sub h3
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (q x * (1 - q x) - 1 / 4) x := fun x ↦ by
    have hnum : HasDerivAt (fun y ↦ p * Real.exp y) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hq : HasDerivAt q (q x * (1 - q x)) x := by
      convert hnum.div (hD_deriv x) (hD_pos x).ne' using 1
      dsimp [q]
      field_simp [(hD_pos x).ne']
    have hlin : HasDerivAt (fun y : ℝ ↦ y / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const 4
    exact (hq.sub_const p).sub hlin
  have hψ_anti : Antitone ψ := by
    refine antitone_of_deriv_nonpos (fun x ↦ (hψ_deriv x).differentiableAt) fun x ↦ ?_
    rw [(hψ_deriv x).deriv]
    nlinarith [sq_nonneg (q x - 1 / 2)]
  have hD0 : D 0 = 1 := by simp [D]
  have hψ0 : ψ 0 = 0 := by simp [ψ, q, hD0]
  have hφ_diff : Differentiable ℝ φ := fun x ↦ (hφ_deriv x).differentiableAt
  have hφ_anti : AntitoneOn φ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hφ_diff.continuous.continuousOn
      hφ_diff.differentiableOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hφ_deriv x).deriv]
    exact (hψ_anti (le_of_lt hx)).trans_eq hψ0
  have hφ0 : φ 0 = 0 := by simp [φ, hD0]
  have hφt : φ t ≤ 0 := (hφ_anti (Set.mem_Ici.mpr le_rfl) ht ht).trans_eq hφ0
  have hlog_le : Real.log (D t) ≤ p * t + t ^ 2 / 8 := by dsimp [φ] at hφt; linarith
  have hD_le : D t ≤ Real.exp (p * t + t ^ 2 / 8) := by
    have hexp := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log (hD_pos t)] at hexp
  calc
    (1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p))
      = Real.exp (-t * p) * D t := by
          dsimp [D]
          rw [mul_add, mul_comm (Real.exp (-t * p)) (1 - p),
            show Real.exp (-t * p) * (p * Real.exp t) = p * (Real.exp (-t * p) * Real.exp t)
              by ring,
            ← Real.exp_add, show -t * p + t = t * (1 - p) by ring]
    _ ≤ Real.exp (-t * p) * Real.exp (p * t + t ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hD_le (Real.exp_pos (-t * p)).le
    _ = Real.exp (t ^ 2 / 8) := by
          rw [← Real.exp_add]
          congr 1
          ring

private theorem bernoulli_mgf_le_exp {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    (1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p)) ≤ Real.exp (t ^ 2 / 8) := by
  rcases le_total 0 t with ht | ht
  · exact bernoulli_mgf_le_exp_nonneg hp0 hp1 ht
  · have h := bernoulli_mgf_le_exp_nonneg (p := 1 - p) (t := -t) (by linarith) (by linarith)
      (by linarith)
    convert h using 1 <;> ring_nf

/-- Exact moment generating function of centered syndrome energy under the Gibbs distribution for a
full-rank `m × n` binary parity-check matrix `H`. -/
theorem IsFullRank.gibbsSyndromeEnergy_mgf_eq {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (h : IsFullRank H) (β t : ℝ) :
    let p : ℝ := 1 / (1 + Real.exp β)
    ∑ x : Fin n → ZMod 2,
        gibbsProb H β x * Real.exp (t * ((hammingNorm (H *ᵥ x) : ℝ) - gibbsMeanEnergy H β)) =
      ((1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p))) ^ m := by
  intro p
  have hmean : gibbsMeanEnergy H β = (m : ℝ) * p := by
    rw [h.gibbsMeanEnergy_eq]; dsimp [p]; ring
  have hterm : ∀ x : Fin n → ZMod 2,
      gibbsProb H β x * Real.exp (t * ((hammingNorm (H *ᵥ x) : ℝ) - gibbsMeanEnergy H β)) =
        (Real.exp (-t * (m : ℝ) * p) / gibbsPartition H β) *
          Real.exp ((t - β) * (hammingNorm (H *ᵥ x) : ℝ)) := by
    intro x
    rw [gibbsProb_def, gibbsWeight_def, hmean]
    calc
      Real.exp (-β * (hammingNorm (H *ᵥ x) : ℝ)) / gibbsPartition H β *
          Real.exp (t * ((hammingNorm (H *ᵥ x) : ℝ) - (m : ℝ) * p))
        = (Real.exp (-β * (hammingNorm (H *ᵥ x) : ℝ)) *
            Real.exp (t * ((hammingNorm (H *ᵥ x) : ℝ) - (m : ℝ) * p))) / gibbsPartition H β := by
            ring
      _ = Real.exp ((-t * (m : ℝ) * p) + (t - β) * (hammingNorm (H *ᵥ x) : ℝ)) /
            gibbsPartition H β := by
            rw [← Real.exp_add]; congr 2; ring
      _ = (Real.exp (-t * (m : ℝ) * p) / gibbsPartition H β) *
            Real.exp ((t - β) * (hammingNorm (H *ᵥ x) : ℝ)) := by
            rw [Real.exp_add]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum,
    h.sum_comp_mulVec (fun s ↦ Real.exp ((t - β) * (hammingNorm s : ℝ))),
    sum_exp_mul_hammingNorm, h.gibbsPartition_eq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - m) := by positivity
  have hexp_pow : Real.exp (-t * (m : ℝ) * p) = (Real.exp (-t * p)) ^ m := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp_pow]
  have hden_pos : (0 : ℝ) < 1 + Real.exp (-β) := by positivity
  have hden_pow_pos : (0 : ℝ) < (1 + Real.exp (-β)) ^ m := by positivity
  have hbase :
      Real.exp (-t * p) * (1 + Real.exp (t - β)) / (1 + Real.exp (-β)) =
        (1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p)) := by
    have hposβ : 0 < 1 + Real.exp β := by positivity
    have h1p : 1 - p = 1 / (1 + Real.exp (-β)) := by
      dsimp [p]
      rw [one_sub_div hposβ.ne', div_eq_div_iff hposβ.ne' hden_pos.ne']
      calc
        (1 + Real.exp β - 1) * (1 + Real.exp (-β))
          = Real.exp β + Real.exp β * Real.exp (-β) := by ring
        _ = Real.exp β + 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ = 1 * (1 + Real.exp β) := by ring
    have hp_eq : p = Real.exp (-β) / (1 + Real.exp (-β)) := by
      dsimp [p]
      rw [div_eq_div_iff hposβ.ne' hden_pos.ne']
      calc
        1 * (1 + Real.exp (-β)) = 1 + Real.exp (-β) := one_mul _
        _ = Real.exp (-β) * Real.exp β + Real.exp (-β) := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ = Real.exp (-β) * (1 + Real.exp β) := by ring
    have hexp_split : Real.exp (t - β) = Real.exp (-β) * Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_shift : Real.exp (-t * p) * Real.exp t = Real.exp (t * (1 - p)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (-t * p) * (1 + Real.exp (t - β)) / (1 + Real.exp (-β))
        = (1 / (1 + Real.exp (-β))) * Real.exp (-t * p) +
            (Real.exp (-β) / (1 + Real.exp (-β))) * (Real.exp (-t * p) * Real.exp t) := by
            rw [hexp_split]; ring
      _ = (1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p)) := by
            rw [← h1p, ← hp_eq, hexp_shift]
  rw [← hbase, div_pow, mul_pow]
  field_simp [h2pos.ne', hden_pow_pos.ne']

private theorem IsFullRank.gibbsSyndromeEnergy_mgf_le {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (h : IsFullRank H) (β t : ℝ) :
    ∑ x : Fin n → ZMod 2,
        gibbsProb H β x * Real.exp (t * ((hammingNorm (H *ᵥ x) : ℝ) - gibbsMeanEnergy H β)) ≤
      Real.exp ((m : ℝ) * t ^ 2 / 8) := by
  rw [h.gibbsSyndromeEnergy_mgf_eq β t]
  set p : ℝ := 1 / (1 + Real.exp β)
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_one (by positivity)]
    linarith [Real.exp_pos β]
  have hbase_nn : 0 ≤ (1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p)) := by
    have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    positivity
  calc
    ((1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p))) ^ m
      ≤ (Real.exp (t ^ 2 / 8)) ^ m := pow_le_pow_left₀ hbase_nn (bernoulli_mgf_le_exp hp0 hp1 t) m
    _ = Real.exp ((m : ℝ) * t ^ 2 / 8) := by rw [← Real.exp_nat_mul]; congr 1; ring

private theorem IsFullRank.gibbsSetProb_tail_le {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (h : IsFullRank H) (hm : 0 < m) (β : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    gibbsSetProb H β (Finset.univ.filter fun x : Fin n → ZMod 2 ↦
        ε < s * ((hammingNorm (H *ᵥ x) : ℝ) - gibbsMeanEnergy H β)) ≤
      Real.exp (-(ε ^ 2 / (2 * (m : ℝ)))) := by
  classical
  set S : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter fun x : Fin n → ZMod 2 ↦
      ε < s * ((hammingNorm (H *ᵥ x) : ℝ) - gibbsMeanEnergy H β)
  set t : ℝ := 4 * ε / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have ht_nn : 0 ≤ t := by positivity
  have hst_sq : (s * t) ^ 2 = t ^ 2 := by rcases hs with rfl | rfl <;> ring
  have hmarkov : Real.exp (t * ε) * gibbsSetProb H β S ≤ Real.exp ((m : ℝ) * t ^ 2 / 8) := by
    rw [gibbsSetProb_def, Finset.mul_sum]
    calc
      ∑ x ∈ S, Real.exp (t * ε) * gibbsProb H β x
        ≤ ∑ x ∈ S, gibbsProb H β x *
            Real.exp ((s * t) * ((hammingNorm (H *ᵥ x) : ℝ) - gibbsMeanEnergy H β)) := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have hxε : ε < s * ((hammingNorm (H *ᵥ x) : ℝ) - gibbsMeanEnergy H β) :=
              (Finset.mem_filter.mp hx).2
            rw [mul_comm (Real.exp (t * ε)) (gibbsProb H β x)]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (gibbsProb_pos H β x).le
            have hle := mul_le_mul_of_nonneg_left hxε.le ht_nn
            linarith
      _ ≤ ∑ x : Fin n → ZMod 2, gibbsProb H β x *
            Real.exp ((s * t) * ((hammingNorm (H *ᵥ x) : ℝ) - gibbsMeanEnergy H β)) :=
            Finset.sum_le_univ_sum_of_nonneg fun x ↦
              mul_nonneg (gibbsProb_pos H β x).le (Real.exp_pos _).le
      _ ≤ Real.exp ((m : ℝ) * (s * t) ^ 2 / 8) := h.gibbsSyndromeEnergy_mgf_le β (s * t)
      _ = Real.exp ((m : ℝ) * t ^ 2 / 8) := by rw [hst_sq]
  have hdiv : gibbsSetProb H β S ≤ Real.exp ((m : ℝ) * t ^ 2 / 8 - t * ε) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos (t * ε)), mul_comm]
    exact hmarkov
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  have hexp_eq : (m : ℝ) * t ^ 2 / 8 - t * ε = -(2 * ε ^ 2 / (m : ℝ)) := by
    dsimp [t]; field_simp [hm_pos.ne']; ring
  rw [hexp_eq]
  have hε2m : 0 ≤ ε ^ 2 / (m : ℝ) := by positivity
  linarith [show ε ^ 2 / (2 * (m : ℝ)) = (1 / 2) * (ε ^ 2 / (m : ℝ)) by ring,
    show 2 * ε ^ 2 / (m : ℝ) = 2 * (ε ^ 2 / (m : ℝ)) by ring]

/-- Upper bound on the Gibbs probability outside the microcanonical energy shell for a full-rank
`m × n` parity-check matrix with `0 < m` and `0 ≤ ω`. -/
theorem IsFullRank.gibbsSetProb_compl_microcanonicalShell_le
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (h : IsFullRank H) (hm : 0 < m)
    {ω : ℝ} (hω : 0 ≤ ω) (β : ℝ) :
    gibbsSetProb H β (Finset.univ \ microcanonicalShell H β ω) ≤
      2 * Real.exp (-((ω * (n : ℝ)) ^ 2 / (2 * (m : ℝ)))) := by
  classical
  set ε : ℝ := ω * (n : ℝ)
  have hε : 0 ≤ ε := mul_nonneg hω (Nat.cast_nonneg n)
  set Spos : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter fun x ↦ ε < (1 : ℝ) * ((hammingNorm (H *ᵥ x) : ℝ) - gibbsMeanEnergy H β)
  set Sneg : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter fun x ↦ ε < (-1 : ℝ) * ((hammingNorm (H *ᵥ x) : ℝ) - gibbsMeanEnergy H β)
  have hsub : Finset.univ \ microcanonicalShell H β ω ⊆ Spos ∪ Sneg := by
    intro x hx
    have hnot : ¬ |gibbsMeanEnergy H β - (hammingNorm (H *ᵥ x) : ℝ)| ≤ ε := by
      simpa [mem_microcanonicalShell_iff, ε] using (Finset.mem_sdiff.mp hx).2
    rcases lt_abs.mp (lt_of_not_ge hnot) with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by linarith⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by linarith⟩)
  have hunion_le :
      gibbsSetProb H β (Spos ∪ Sneg) ≤ gibbsSetProb H β Spos + gibbsSetProb H β Sneg := by
    rw [gibbsSetProb_def, gibbsSetProb_def, gibbsSetProb_def]
    have hui := Finset.sum_union_inter (s₁ := Spos) (s₂ := Sneg) (f := gibbsProb H β)
    have hinter : 0 ≤ ∑ x ∈ Spos ∩ Sneg, gibbsProb H β x :=
      Finset.sum_nonneg fun x _ ↦ (gibbsProb_pos H β x).le
    linarith
  have hpos_le := h.gibbsSetProb_tail_le hm β hε 1 (Or.inl rfl)
  have hneg_le := h.gibbsSetProb_tail_le hm β hε (-1) (Or.inr rfl)
  calc
    gibbsSetProb H β (Finset.univ \ microcanonicalShell H β ω)
      ≤ gibbsSetProb H β (Spos ∪ Sneg) := gibbsSetProb_mono H β hsub
    _ ≤ gibbsSetProb H β Spos + gibbsSetProb H β Sneg := hunion_le
    _ ≤ Real.exp (-(ε ^ 2 / (2 * (m : ℝ)))) + Real.exp (-(ε ^ 2 / (2 * (m : ℝ)))) :=
        add_le_add hpos_le hneg_le
    _ = 2 * Real.exp (-((ω * (n : ℝ)) ^ 2 / (2 * (m : ℝ)))) := by ring

/-- Lower bound on the Gibbs probability of the microcanonical energy shell for a full-rank `m × n`
parity-check matrix with `0 < m` and `0 ≤ ω`. -/
theorem IsFullRank.gibbsSetProb_microcanonicalShell_ge
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (h : IsFullRank H) (hm : 0 < m)
    {ω : ℝ} (hω : 0 ≤ ω) (β : ℝ) :
    1 - 2 * Real.exp (-((ω * (n : ℝ)) ^ 2 / (2 * (m : ℝ)))) ≤
      gibbsSetProb H β (microcanonicalShell H β ω) := by
  have hsum :
      gibbsSetProb H β (microcanonicalShell H β ω) +
        gibbsSetProb H β (Finset.univ \ microcanonicalShell H β ω) = 1 := by
    simpa [Finset.univ_inter] using
      gibbsSetProb_inter_add_sdiff H β Finset.univ (microcanonicalShell H β ω)
  linarith [h.gibbsSetProb_compl_microcanonicalShell_le hm hω β]

/-- Rate-independent upper bound on the Gibbs probability outside the microcanonical energy shell
for any full-rank `m × n` parity-check matrix (including `m = 0`) and `0 ≤ ω`. -/
theorem IsFullRank.gibbsSetProb_compl_microcanonicalShell_le_of_fullRank
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (h : IsFullRank H)
    {ω : ℝ} (hω : 0 ≤ ω) (β : ℝ) :
    gibbsSetProb H β (Finset.univ \ microcanonicalShell H β ω) ≤
      2 * Real.exp (-(ω ^ 2 * (n : ℝ) / 2)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hshell : microcanonicalShell H β ω = Finset.univ := by
      ext x
      simp only [mem_microcanonicalShell_iff, Finset.mem_univ, iff_true]
      have hmean : gibbsMeanEnergy H β = 0 := by rw [h.gibbsMeanEnergy_eq]; simp
      have hnorm : hammingNorm (H *ᵥ x) = 0 := by
        rw [hammingNorm_eq_zero]; ext i; exact Fin.elim0 i
      rw [hmean, hnorm, Nat.cast_zero, sub_self, abs_zero]
      exact mul_nonneg hω (Nat.cast_nonneg n)
    rw [hshell, Finset.sdiff_self, gibbsSetProb_empty]
    positivity
  · refine (h.gibbsSetProb_compl_microcanonicalShell_le hm hω β).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hmn : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h.le_card
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [neg_le_neg_iff, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left hmn (by positivity : 0 ≤ ω ^ 2 * (n : ℝ))
    linarith [show ω ^ 2 * (n : ℝ) / 2 * (2 * (m : ℝ)) = ω ^ 2 * (n : ℝ) * (m : ℝ) by ring,
      show (ω * (n : ℝ)) ^ 2 = ω ^ 2 * (n : ℝ) * (n : ℝ) by ring]

/-- Combined exact partition function and microcanonical concentration bound for a full-rank
`m × n` binary parity-check matrix with `0 < m` and `0 ≤ ω`. -/
theorem lem_xi_beta_weight {H : Matrix (Fin m) (Fin n) (ZMod 2)} (h : IsFullRank H) (hm : 0 < m)
    {ω : ℝ} (hω : 0 ≤ ω) (β : ℝ) :
    gibbsPartition H β = (2 : ℝ) ^ (n - m) * (1 + Real.exp (-β)) ^ m ∧
      1 - 2 * Real.exp (-((ω * (n : ℝ)) ^ 2 / (2 * (m : ℝ)))) ≤
        gibbsSetProb H β (microcanonicalShell H β ω) :=
  ⟨h.gibbsPartition_eq β, h.gibbsSetProb_microcanonicalShell_ge hm hω β⟩

end MicrocanonicalConcentration

/-! ### 2. Atypical Subsets Carry Almost No Weight -/

section AtypicalSubsets

variable {m n : ℕ}

/-- The total Gibbs probability of any pairwise disjoint family of atypical subsets is at most
twice the Gibbs probability outside the microcanonical energy shell. -/
theorem sum_gibbsSetProb_le_two_mul_compl_microcanonicalShell
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β ω : ℝ)
    {ℱ : Finset (Finset (Fin n → ZMod 2))}
    (hdisj : (ℱ : Set (Finset (Fin n → ZMod 2))).PairwiseDisjoint id)
    (hatyp : ∀ Ω ∈ ℱ, IsAtypicalSubset H β ω Ω) :
    ∑ Ω ∈ ℱ, gibbsSetProb H β Ω ≤
      2 * gibbsSetProb H β (Finset.univ \ microcanonicalShell H β ω) := by
  calc
    ∑ Ω ∈ ℱ, gibbsSetProb H β Ω
      ≤ ∑ Ω ∈ ℱ, 2 * gibbsSetProb H β (Ω \ microcanonicalShell H β ω) :=
        Finset.sum_le_sum fun Ω hΩ ↦ (hatyp Ω hΩ).prob_le_two_mul_sdiff
    _ = 2 * ∑ Ω ∈ ℱ, gibbsSetProb H β (Ω \ microcanonicalShell H β ω) := (Finset.mul_sum ..).symm
    _ = 2 * gibbsSetProb H β (ℱ.biUnion fun Ω ↦ Ω \ microcanonicalShell H β ω) := by
        rw [gibbsSetProb_biUnion H β]
        intro Ω₁ hΩ₁ Ω₂ hΩ₂ hne
        exact (hdisj hΩ₁ hΩ₂ hne).mono Finset.sdiff_subset Finset.sdiff_subset
    _ ≤ 2 * gibbsSetProb H β (Finset.univ \ microcanonicalShell H β ω) := by
        refine mul_le_mul_of_nonneg_left (gibbsSetProb_mono H β ?_) (by norm_num)
        intro x hx
        obtain ⟨Ω, _, hxΩ⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hxΩ).2⟩

/-- For a full-rank `m × n` parity-check matrix with `0 < m` and `0 ≤ ω`, the total Gibbs weight
of all atypical subsets in any pairwise disjoint family `ℱ` is at most
`4 * exp (-((ω * n) ^ 2 / (2 * m)))`. -/
theorem lem_atypical_clusters {H : Matrix (Fin m) (Fin n) (ZMod 2)} (h : IsFullRank H)
    (hm : 0 < m) {ω : ℝ} (hω : 0 ≤ ω) (β : ℝ)
    [DecidablePred (IsAtypicalSubset H β ω)]
    {ℱ : Finset (Finset (Fin n → ZMod 2))}
    (hdisj : (ℱ : Set (Finset (Fin n → ZMod 2))).PairwiseDisjoint id) :
    ∑ Ω ∈ ℱ.filter (IsAtypicalSubset H β ω), gibbsSetProb H β Ω ≤
      4 * Real.exp (-((ω * (n : ℝ)) ^ 2 / (2 * (m : ℝ)))) := by
  have hsub := sum_gibbsSetProb_le_two_mul_compl_microcanonicalShell H β ω
    (hdisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    (fun _ hΩ ↦ (Finset.mem_filter.mp hΩ).2)
  linarith [h.gibbsSetProb_compl_microcanonicalShell_le hm hω β]

/-- Rate-independent upper bound `4 * exp (-(ω ^ 2 * n / 2))` on the total Gibbs weight of all
atypical subsets in any pairwise disjoint family `ℱ` for any full-rank `m × n` parity-check
matrix (including `m = 0`) and `0 ≤ ω`. -/
theorem sum_atypical_gibbsSetProb_le_of_fullRank {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (h : IsFullRank H) {ω : ℝ} (hω : 0 ≤ ω) (β : ℝ)
    [DecidablePred (IsAtypicalSubset H β ω)]
    {ℱ : Finset (Finset (Fin n → ZMod 2))}
    (hdisj : (ℱ : Set (Finset (Fin n → ZMod 2))).PairwiseDisjoint id) :
    ∑ Ω ∈ ℱ.filter (IsAtypicalSubset H β ω), gibbsSetProb H β Ω ≤
      4 * Real.exp (-(ω ^ 2 * (n : ℝ) / 2)) := by
  have hsub := sum_gibbsSetProb_le_two_mul_compl_microcanonicalShell H β ω
    (hdisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    (fun _ hΩ ↦ (Finset.mem_filter.mp hΩ).2)
  linarith [h.gibbsSetProb_compl_microcanonicalShell_le_of_fullRank hω β]

end AtypicalSubsets

/-! ### 3. Classical Bottleneck Theorem -/

section ClassicalBottleneck

/-- Classical bottleneck theorem: if `M` is a column-stochastic Markov kernel on a finite state
space `χ` with steady state `π`, and `χ = A ⊔ B₁ ⊔ B₂ ⊔ C` is a partition such that `M` has no
transitions from `A` to `B₂ ∪ C` or from `C` to `A ∪ B₁`, then the normalized restriction `πA` of
`π` to `A` satisfies `‖M πA - πA‖₁ ≤ 2 * π(B₁ ∪ B₂) / π(A)`. -/
theorem classical_bottleneck_theorem {χ : Type*} [Fintype χ] [DecidableEq χ]
    (M : χ → χ → ℝ) (π : χ → ℝ) (A B₁ B₂ C : Finset χ)
    (hM_nonneg : ∀ x y, 0 ≤ M x y)
    (hM_col : ∀ y, ∑ x : χ, M x y = 1)
    (hπ_nonneg : ∀ x, 0 ≤ π x)
    (hπ_steady : ∀ x, ∑ y : χ, M x y * π y = π x)
    (hAB₁ : Disjoint A B₁) (hAB₂ : Disjoint A B₂) (hAC : Disjoint A C)
    (hB₁B₂ : Disjoint B₁ B₂) (hB₁C : Disjoint B₁ C) (hB₂C : Disjoint B₂ C)
    (hcover : A ∪ B₁ ∪ B₂ ∪ C = Finset.univ)
    (hzero_out : ∀ x ∈ B₂ ∪ C, ∀ y ∈ A, M x y = 0)
    (hzero_in : ∀ x ∈ A ∪ B₁, ∀ y ∈ C, M x y = 0)
    (hπA_pos : 0 < ∑ x ∈ A, π x) :
    let πA : χ → ℝ := fun x ↦ if x ∈ A then π x / (∑ z ∈ A, π z) else 0
    ∑ x : χ, |(∑ y : χ, M x y * πA y) - πA x| ≤
      2 * (∑ x ∈ B₁ ∪ B₂, π x) / (∑ x ∈ A, π x) := by
  intro πA
  set Z : ℝ := ∑ z ∈ A, π z
  have hZ_pos : 0 < Z := hπA_pos
  have hMπA : ∀ x : χ, ∑ y : χ, M x y * πA y = (∑ y ∈ A, M x y * π y) / Z := by
    intro x
    have hite : ∀ y : χ, M x y * πA y = if y ∈ A then (M x y * π y) * Z⁻¹ else 0 := by
      intro y; dsimp [πA]; split_ifs <;> ring
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
  have hscale : ∀ x : χ,
      |(∑ y : χ, M x y * πA y) - πA x| =
        |(∑ y ∈ A, M x y * π y) - (if x ∈ A then π x else 0)| * Z⁻¹ := by
    intro x
    rw [hMπA x]
    have hπA_eq : πA x = (if x ∈ A then π x else 0) / Z := by
      by_cases hx : x ∈ A <;> simp [πA, hx, Z]
    rw [hπA_eq, ← sub_div, abs_div, abs_of_pos hZ_pos, div_eq_mul_inv]
  simp_rw [hscale]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ hZ_pos.le
  set f : χ → ℝ := fun x ↦ |(∑ y ∈ A, M x y * π y) - (if x ∈ A then π x else 0)|
  have hdisj_AB₁_B₂ : Disjoint (A ∪ B₁) B₂ := Finset.disjoint_union_left.mpr ⟨hAB₂, hB₁B₂⟩
  have hdisj_AB₁B₂_C : Disjoint (A ∪ B₁ ∪ B₂) C :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAC, hB₁C⟩, hB₂C⟩
  have hsplit :
      ∑ x : χ, f x =
        (∑ x ∈ A, f x) + (∑ x ∈ B₁, f x) + (∑ x ∈ B₂, f x) + (∑ x ∈ C, f x) := by
    rw [← hcover, Finset.sum_union hdisj_AB₁B₂_C, Finset.sum_union hdisj_AB₁_B₂,
      Finset.sum_union hAB₁]
  have hsum_A : ∑ x ∈ A, f x ≤ ∑ y ∈ B₁ ∪ B₂, π y := by
    have hterm_A : ∀ x ∈ A, f x = ∑ y ∈ B₁ ∪ B₂, M x y * π y := by
      intro x hx
      dsimp [f]
      simp only [hx, ↓reduceIte]
      have hdecomp :
          ∑ y : χ, M x y * π y =
            (∑ y ∈ A, M x y * π y) + (∑ y ∈ B₁ ∪ B₂, M x y * π y) +
              (∑ y ∈ C, M x y * π y) := by
        rw [← hcover, Finset.sum_union hdisj_AB₁B₂_C, Finset.union_assoc,
          Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hAB₁, hAB₂⟩)]
      have hC_zero : ∑ y ∈ C, M x y * π y = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by rw [hzero_in x (Finset.mem_union_left _ hx) y hy, zero_mul]
      have hdiff : (∑ y ∈ A, M x y * π y) - π x = -(∑ y ∈ B₁ ∪ B₂, M x y * π y) := by
        linarith [hπ_steady x, hdecomp, hC_zero]
      rw [hdiff, abs_neg, abs_of_nonneg]
      exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (hM_nonneg x y) (hπ_nonneg y)
    rw [Finset.sum_congr rfl hterm_A, Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [← Finset.sum_mul]
    have hcol_le : ∑ x ∈ A, M x y ≤ 1 := by
      rw [← hM_col y]
      exact Finset.sum_le_univ_sum_of_nonneg fun x ↦ hM_nonneg x y
    simpa using mul_le_mul_of_nonneg_right hcol_le (hπ_nonneg y)
  have hsum_B₁ : ∑ x ∈ B₁, f x ≤ ∑ x ∈ B₁ ∪ B₂, π x := by
    calc
      ∑ x ∈ B₁, f x ≤ ∑ x ∈ B₁, π x := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hxA : x ∉ A := Finset.disjoint_right.mp hAB₁ hx
        dsimp [f]
        simp only [hxA, ↓reduceIte, sub_zero]
        rw [abs_of_nonneg]
        · rw [← hπ_steady x]
          exact Finset.sum_le_univ_sum_of_nonneg fun y ↦ mul_nonneg (hM_nonneg x y) (hπ_nonneg y)
        · exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (hM_nonneg x y) (hπ_nonneg y)
      _ ≤ ∑ x ∈ B₁ ∪ B₂, π x :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun x _ _ ↦ hπ_nonneg x
  have hsum_B₂ : ∑ x ∈ B₂, f x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      dsimp [f]
      simp only [Finset.disjoint_right.mp hAB₂ hx, ↓reduceIte, sub_zero]
      rw [Finset.sum_eq_zero fun y hy ↦ by
            rw [hzero_out x (Finset.mem_union_left _ hx) y hy, zero_mul],
        abs_zero]
  have hsum_C : ∑ x ∈ C, f x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      dsimp [f]
      simp only [Finset.disjoint_right.mp hAC hx, ↓reduceIte, sub_zero]
      rw [Finset.sum_eq_zero fun y hy ↦ by
            rw [hzero_out x (Finset.mem_union_right _ hx) y hy, zero_mul],
        abs_zero]
  change ∑ x : χ, f x ≤ 2 * ∑ x ∈ B₁ ∪ B₂, π x
  linarith [hsplit, hsum_A, hsum_B₁, hsum_B₂, hsum_C]

/-- Specialization of the classical bottleneck theorem to the Gibbs distribution `gibbsProb H β`
and any local Markov kernel `M` with jump range at most `(η / 2) * n`: the restricted Gibbs state
on a nonempty subset `Ω` has `L¹` stationarity error at most
`2 * (p_G(∂_η Ω) / p_G(Ω))`. -/
theorem classical_bottleneck_hammingBoundary {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (M : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ℝ)
    (Ω : Finset (Fin n → ZMod 2)) (hΩ : Ω.Nonempty)
    {η : ℝ} (hη : 0 < η)
    (hM_nonneg : ∀ x y, 0 ≤ M x y)
    (hM_col : ∀ y, ∑ x : Fin n → ZMod 2, M x y = 1)
    (hM_steady : ∀ x, ∑ y : Fin n → ZMod 2, M x y * gibbsProb H β y = gibbsProb H β x)
    (hM_local : ∀ x y, (η / 2) * (n : ℝ) < (hammingDist x y : ℝ) → M x y = 0) :
    ∑ x : Fin n → ZMod 2,
        |(∑ y : Fin n → ZMod 2, M x y * restrictedGibbsProb H β Ω y) -
          restrictedGibbsProb H β Ω x| ≤
      2 * (gibbsSetProb H β (hammingBoundary η Ω) / gibbsSetProb H β Ω) := by
  set B₁ : Finset (Fin n → ZMod 2) := hammingBoundary (η / 2) Ω
  set B₂ : Finset (Fin n → ZMod 2) := hammingBoundary η Ω \ B₁
  set C : Finset (Fin n → ZMod 2) := Finset.univ \ (Ω ∪ hammingBoundary η Ω)
  have hB₁_sub : B₁ ⊆ hammingBoundary η Ω := by
    intro x hx
    obtain ⟨hxΩ, y, hyΩ, hdy⟩ := (mem_hammingBoundary_iff (η / 2) Ω x).mp hx
    refine (mem_hammingBoundary_iff η Ω x).mpr ⟨hxΩ, y, hyΩ, hdy.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  have hB_union : B₁ ∪ B₂ = hammingBoundary η Ω := Finset.union_sdiff_of_subset hB₁_sub
  have hAB₁ : Disjoint Ω B₁ :=
    Finset.disjoint_right.mpr fun _ hx ↦ ((mem_hammingBoundary_iff (η / 2) Ω _).mp hx).1
  have hAB₂ : Disjoint Ω B₂ :=
    Finset.disjoint_right.mpr fun _ hx ↦
      ((mem_hammingBoundary_iff η Ω _).mp (Finset.mem_sdiff.mp hx).1).1
  have hB₁B₂ : Disjoint B₁ B₂ := Finset.disjoint_sdiff
  have hAC : Disjoint Ω C :=
    Finset.disjoint_right.mpr fun _ hx hxΩ ↦
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hxΩ)
  have hB₁C : Disjoint B₁ C :=
    Finset.disjoint_right.mpr fun _ hx hxB₁ ↦
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ (hB₁_sub hxB₁))
  have hB₂C : Disjoint B₂ C :=
    Finset.disjoint_right.mpr fun _ hx hxB₂ ↦
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxB₂).1)
  have hcover : Ω ∪ B₁ ∪ B₂ ∪ C = Finset.univ := by
    rw [Finset.union_assoc Ω B₁ B₂, hB_union]
    exact Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hzero_out : ∀ x ∈ B₂ ∪ C, ∀ y ∈ Ω, M x y = 0 := by
    intro x hx y hy
    have hxΩ : x ∉ Ω := by
      rcases Finset.mem_union.mp hx with hB₂ | hC
      · exact Finset.disjoint_right.mp hAB₂ hB₂
      · exact Finset.disjoint_right.mp hAC hC
    have hxB₁ : x ∉ B₁ := by
      rcases Finset.mem_union.mp hx with hB₂ | hC
      · exact Finset.disjoint_right.mp hB₁B₂ hB₂
      · exact Finset.disjoint_right.mp hB₁C hC
    refine hM_local x y ?_
    by_contra hle
    push Not at hle
    exact hxB₁ ((mem_hammingBoundary_iff (η / 2) Ω x).mpr ⟨hxΩ, y, hy, hle⟩)
  have hzero_in : ∀ x ∈ Ω ∪ B₁, ∀ y ∈ C, M x y = 0 := by
    intro x hx y hy
    have hy_not : y ∉ Ω ∪ hammingBoundary η Ω := (Finset.mem_sdiff.mp hy).2
    have hyΩ : y ∉ Ω := fun h ↦ hy_not (Finset.mem_union_left _ h)
    have hyB : y ∉ hammingBoundary η Ω := fun h ↦ hy_not (Finset.mem_union_right _ h)
    have hy_far : ∀ z ∈ Ω, η * (n : ℝ) < (hammingDist y z : ℝ) := by
      intro z hz
      by_contra hle
      push Not at hle
      exact hyB ((mem_hammingBoundary_iff η Ω y).mpr ⟨hyΩ, z, hz, hle⟩)
    refine hM_local x y ?_
    rcases Finset.mem_union.mp hx with hxΩ | hxB₁
    · have h1 := hy_far x hxΩ
      rw [hammingDist_comm] at h1
      have h2 : (η / 2) * (n : ℝ) ≤ η * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
      linarith
    · obtain ⟨_, z, hzΩ, hxz⟩ := (mem_hammingBoundary_iff (η / 2) Ω x).mp hxB₁
      have hyz := hy_far z hzΩ
      have htri : (hammingDist y z : ℝ) ≤ (hammingDist x y : ℝ) + (hammingDist x z : ℝ) := by
        have hnat : hammingDist y z ≤ hammingDist y x + hammingDist x z :=
          hammingDist_triangle y x z
        rw [hammingDist_comm y x] at hnat
        exact_mod_cast hnat
      linarith
  have hπA_pos : 0 < ∑ x ∈ Ω, gibbsProb H β x := by
    rw [← gibbsSetProb_def, gibbsSetProb_pos_iff]; exact hΩ
  have hbot := classical_bottleneck_theorem M (gibbsProb H β) Ω B₁ B₂ C
    hM_nonneg hM_col (fun x ↦ (gibbsProb_pos H β x).le) hM_steady
    hAB₁ hAB₂ hAC hB₁B₂ hB₁C hB₂C hcover hzero_out hzero_in hπA_pos
  have hrest_eq :
      (fun x ↦ if x ∈ Ω then gibbsProb H β x / (∑ z ∈ Ω, gibbsProb H β z) else 0) =
        restrictedGibbsProb H β Ω := by
    ext x; rw [restrictedGibbsProb_apply, gibbsSetProb_def]
  rw [hrest_eq, hB_union, ← gibbsSetProb_def, ← gibbsSetProb_def, mul_div_assoc] at hbot
  exact hbot

end ClassicalBottleneck

/-! ### 4. Coarse-Graining Entropy Inequality and Typicalization Lemma -/

section Typicalization

variable {m n : ℕ}

/-- Subadditivity (coarse-graining inequality) for `shannonTerm`: merging nonnegative weights
cannot increase the sum of `-w_i log₂ w_i`. -/
theorem shannonTerm_sum_le_sum_shannonTerm {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    shannonTerm (∑ i ∈ s, w i) ≤ ∑ i ∈ s, shannonTerm (w i) := by
  set S : ℝ := ∑ i ∈ s, w i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hw
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · rw [← hS0, shannonTerm_zero]
    have hzero : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hS0.symm
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, shannonTerm_zero]]
  · rw [shannonTerm_of_pos hS_pos]
    have hlhs : -(S * Real.logb 2 S) = ∑ i ∈ s, -(w i * Real.logb 2 S) := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
    rw [hlhs]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rcases eq_or_lt_of_le (hw i hi) with hwi0 | hwi_pos
    · rw [← hwi0, zero_mul, neg_zero, shannonTerm_zero]
    · rw [shannonTerm_of_pos hwi_pos, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le (by norm_num) hwi_pos (Finset.single_le_sum hw hi))
        hwi_pos.le

private theorem shannonTerm_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    shannonTerm (a + b) ≤ shannonTerm a + shannonTerm b := by
  have h := shannonTerm_sum_le_sum_shannonTerm (Finset.univ : Finset (Fin 2)) ![a, b] fun i _ ↦ by
    fin_cases i
    · simpa using ha
    · simpa using hb
  simpa [Fin.sum_univ_two] using h

/-- Absorbs all atypical components of a configuration partition `P` into the junk subset,
retaining only the typical components at inverse temperature `β` and shell width `ω`. -/
noncomputable def typicalizePartition (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β ω : ℝ)
    (P : ConfigPartition n) : ConfigPartition n := by
  classical
  refine
    { components := P.components.filter (IsTypicalSubset H β ω)
      junk := P.junk ∪ (P.components.filter (IsAtypicalSubset H β ω)).biUnion id
      components_disjoint :=
        P.components_disjoint.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      disjoint_junk := ?_
      components_nonempty := fun Ω hΩ ↦
        P.components_nonempty Ω (Finset.mem_filter.mp hΩ).1
      cover := ?_ }
  · intro Ω hΩ
    obtain ⟨hΩ_mem, hΩ_typ⟩ := Finset.mem_filter.mp hΩ
    refine Finset.disjoint_union_right.mpr ⟨P.disjoint_junk Ω hΩ_mem, ?_⟩
    rw [disjoint_comm, Finset.disjoint_biUnion_left]
    intro Ω' hΩ'
    obtain ⟨hΩ'_mem, hΩ'_atyp⟩ := Finset.mem_filter.mp hΩ'
    have hne : Ω' ≠ Ω := fun heq ↦ hΩ'_atyp (heq ▸ hΩ_typ)
    exact P.components_disjoint hΩ'_mem hΩ_mem hne
  · ext x
    simp only [Finset.mem_univ, iff_true]
    have hx : x ∈ P.components.biUnion id ∪ P.junk := by rw [P.cover]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp hx with hx_bi | hx_junk
    · obtain ⟨Ω, hΩ_mem, hxΩ⟩ := Finset.mem_biUnion.mp hx_bi
      simp only [id_eq] at hxΩ
      by_cases htyp : IsTypicalSubset H β ω Ω
      · exact Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨Ω, Finset.mem_filter.mpr ⟨hΩ_mem, htyp⟩, hxΩ⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr
            ⟨Ω, Finset.mem_filter.mpr ⟨hΩ_mem, (isAtypicalSubset_iff H β ω Ω).mpr htyp⟩, hxΩ⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx_junk)

/-- Membership characterization for the components of `typicalizePartition`. -/
@[simp]
theorem mem_typicalizePartition_components_iff (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β ω : ℝ)
    (P : ConfigPartition n) (Ω : Finset (Fin n → ZMod 2)) :
    Ω ∈ (typicalizePartition H β ω P).components ↔
      Ω ∈ P.components ∧ IsTypicalSubset H β ω Ω := by
  classical
  simp [typicalizePartition]

/-- Explicit filter expression for the components of `typicalizePartition`. -/
theorem typicalizePartition_components (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β ω : ℝ)
    (P : ConfigPartition n) [DecidablePred (IsTypicalSubset H β ω)] :
    (typicalizePartition H β ω P).components = P.components.filter (IsTypicalSubset H β ω) := by
  ext Ω
  simp [mem_typicalizePartition_components_iff]

/-- Explicit expression for the junk subset of `typicalizePartition`. -/
theorem typicalizePartition_junk (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β ω : ℝ)
    (P : ConfigPartition n) [DecidablePred (IsAtypicalSubset H β ω)] :
    (typicalizePartition H β ω P).junk =
      P.junk ∪ (P.components.filter (IsAtypicalSubset H β ω)).biUnion id := by
  classical
  ext x
  simp [typicalizePartition]

/-- Every component of `typicalizePartition H β ω P` is a typical subset at `(β, ω)`. -/
theorem mem_typicalizePartition_components_isTypical (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (β ω : ℝ) (P : ConfigPartition n) {Ω : Finset (Fin n → ZMod 2)}
    (hΩ : Ω ∈ (typicalizePartition H β ω P).components) :
    IsTypicalSubset H β ω Ω :=
  ((mem_typicalizePartition_components_iff H β ω P Ω).mp hΩ).2

/-- Exact Gibbs probability of the junk subset of `typicalizePartition`. -/
theorem gibbsSetProb_typicalizePartition_junk (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β ω : ℝ)
    (P : ConfigPartition n) [DecidablePred (IsAtypicalSubset H β ω)] :
    gibbsSetProb H β (typicalizePartition H β ω P).junk =
      gibbsSetProb H β P.junk +
        ∑ Ω ∈ P.components.filter (IsAtypicalSubset H β ω), gibbsSetProb H β Ω := by
  rw [typicalizePartition_junk]
  have hdisj : Disjoint P.junk ((P.components.filter (IsAtypicalSubset H β ω)).biUnion id) := by
    rw [disjoint_comm, Finset.disjoint_biUnion_left]
    intro Ω hΩ
    exact P.disjoint_junk Ω (Finset.mem_filter.mp hΩ).1
  rw [gibbsSetProb_union_of_disjoint H β hdisj,
    gibbsSetProb_biUnion H β
      (P.components_disjoint.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  rfl

/-- Absorbing atypical components into the junk subset cannot increase the configurational
Shannon entropy of a Gibbs state decomposition. -/
theorem gibbsDecompConfigEntropy_typicalize_le (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β ω : ℝ)
    (P : ConfigPartition n) :
    gibbsDecompConfigEntropy H β (typicalizePartition H β ω P) ≤
      gibbsDecompConfigEntropy H β P := by
  classical
  rw [gibbsDecompConfigEntropy_def, gibbsDecompConfigEntropy_def,
    typicalizePartition_components, gibbsSetProb_typicalizePartition_junk]
  have hatyp_eq :
      P.components.filter (IsAtypicalSubset H β ω) =
        P.components.filter (fun Ω ↦ ¬ IsTypicalSubset H β ω Ω) := by
    ext Ω; simp [isAtypicalSubset_iff]
  have hsplit :
      ∑ Ω ∈ P.components, shannonTerm (gibbsSetProb H β Ω) =
        (∑ Ω ∈ P.components.filter (IsTypicalSubset H β ω), shannonTerm (gibbsSetProb H β Ω)) +
          ∑ Ω ∈ P.components.filter (IsAtypicalSubset H β ω), shannonTerm (gibbsSetProb H β Ω) := by
    rw [hatyp_eq]
    exact (Finset.sum_filter_add_sum_filter_not P.components (IsTypicalSubset H β ω)
      (fun Ω ↦ shannonTerm (gibbsSetProb H β Ω))).symm
  have hjunk_le :
      shannonTerm (gibbsSetProb H β P.junk +
          ∑ Ω ∈ P.components.filter (IsAtypicalSubset H β ω), gibbsSetProb H β Ω) ≤
        shannonTerm (gibbsSetProb H β P.junk) +
          ∑ Ω ∈ P.components.filter (IsAtypicalSubset H β ω), shannonTerm (gibbsSetProb H β Ω) := by
    have hsum_nn :
        0 ≤ ∑ Ω ∈ P.components.filter (IsAtypicalSubset H β ω), gibbsSetProb H β Ω :=
      Finset.sum_nonneg fun Ω _ ↦ gibbsSetProb_nonneg H β Ω
    refine (shannonTerm_add_le (gibbsSetProb_nonneg H β P.junk) hsum_nn).trans ?_
    exact add_le_add le_rfl
      (shannonTerm_sum_le_sum_shannonTerm _ _ fun Ω _ ↦ gibbsSetProb_nonneg H β Ω)
  linarith

/-- Absorbing atypical components into the junk subset cannot increase the configurational
entropy density of a Gibbs state decomposition. -/
theorem gibbsDecompConfigEntropyDensity_typicalize_le (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (β ω : ℝ) (P : ConfigPartition n) :
    gibbsDecompConfigEntropyDensity H β (typicalizePartition H β ω P) ≤
      gibbsDecompConfigEntropyDensity H β P :=
  div_le_div_of_nonneg_right (gibbsDecompConfigEntropy_typicalize_le H β ω P) (Nat.cast_nonneg n)

/-- Typicalization of a Gibbs state decomposition: for a full-rank code family with diverging block
length and any `ω > 0`, absorbing all atypical components of a Gibbs state decomposition `P` into
the junk subset yields a valid Gibbs state decomposition whose components are all typical and whose
configurational entropy density is at most that of `P`. -/
theorem lem_gibbs_decomposition_typical {F : CodeFamily} {β ω : ℝ}
    {P : ∀ k, ConfigPartition (F.blockLen k)}
    (hfull : ∀ k, IsFullRank (F.matrix k))
    (hn : Filter.Tendsto F.blockLen Filter.atTop Filter.atTop)
    (hP : IsGibbsDecomposition F β P) (hω : 0 < ω) :
    IsGibbsDecomposition F β (fun k ↦ typicalizePartition (F.matrix k) β ω (P k)) ∧
    (∀ k, ∀ Ω ∈ (typicalizePartition (F.matrix k) β ω (P k)).components,
      IsTypicalSubset (F.matrix k) β ω Ω) ∧
    (∀ k, gibbsDecompConfigEntropyDensity (F.matrix k) β
        (typicalizePartition (F.matrix k) β ω (P k)) ≤
      gibbsDecompConfigEntropyDensity (F.matrix k) β (P k)) := by
  classical
  obtain ⟨⟨η, hη, Δ, hΔ_tendsto, hΔ_bound⟩, hjunk_tendsto⟩ :=
    (isGibbsDecomposition_iff F β P).mp hP
  refine ⟨(isGibbsDecomposition_iff F β _).mpr ⟨⟨η, hη, Δ, hΔ_tendsto, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro k Ω hΩ
    exact hΔ_bound k Ω ((mem_typicalizePartition_components_iff ..).mp hΩ).1
  · have htail_tendsto :
        Filter.Tendsto (fun k ↦ 4 * Real.exp (-(ω ^ 2 * (F.blockLen k : ℝ) / 2)))
          Filter.atTop (nhds 0) := by
      have hn_real : Filter.Tendsto (fun k ↦ (F.blockLen k : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp hn
      have hscale :
          Filter.Tendsto (fun k ↦ (ω ^ 2 / 2) * (F.blockLen k : ℝ)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity : 0 < ω ^ 2 / 2) hn_real
      have hneg :
          Filter.Tendsto (fun k ↦ -(ω ^ 2 * (F.blockLen k : ℝ) / 2)) Filter.atTop Filter.atBot :=
        (Filter.tendsto_neg_atTop_atBot.comp hscale).congr fun k ↦ by
          dsimp [Function.comp]; ring
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 4
    have hupper_tendsto :
        Filter.Tendsto
          (fun k ↦ gibbsSetProb (F.matrix k) β (P k).junk +
            4 * Real.exp (-(ω ^ 2 * (F.blockLen k : ℝ) / 2)))
          Filter.atTop (nhds 0) := by
      simpa using hjunk_tendsto.add htail_tendsto
    refine squeeze_zero (fun k ↦ gibbsSetProb_nonneg (F.matrix k) β _) (fun k ↦ ?_) hupper_tendsto
    rw [gibbsSetProb_typicalizePartition_junk]
    exact add_le_add le_rfl
      (sum_atypical_gibbsSetProb_le_of_fullRank (hfull k) hω.le β (P k).components_disjoint)
  · intro k Ω hΩ
    exact mem_typicalizePartition_components_isTypical (F.matrix k) β ω (P k) hΩ
  · intro k
    exact gibbsDecompConfigEntropyDensity_typicalize_le (F.matrix k) β ω (P k)

end Typicalization

end Papers.arxiv_2507_13342

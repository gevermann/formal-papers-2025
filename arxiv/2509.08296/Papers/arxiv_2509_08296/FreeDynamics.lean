module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassahun H. Betre, Nathan Lewis, "Dynamical
   Quantum Multigraphs", arXiv:2509.08296 (v1), https://arxiv.org/abs/2509.08296. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
public import Papers.arxiv_2509_08296.PolyaEnumeration
public import Papers.arxiv_2509_08296.EnsembleAndMetropolis

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The Free Quantum Multigraph Theory: Thermodynamics, `G(N, p)`, and Pólya Enumeration
Formalizes Section 4.1 (lines 815–905) of Kassahun Betre and Nathan Lewis, *Dynamical Quantum
Multigraphs* (`arXiv:2509.08296v1`): free Hamiltonian & ground state (Eq. 818, line 820), labeled
partition function & thermodynamic functions (Eqs. 822–833), subgraph expectation & `G(Fin N, p)`
(Eqs. 837–850), largest component (line 850), and unlabeled Pólya enumeration (Eqs. 855–867).
-/

public section

namespace Papers.arxiv_2509_08296

open scoped BigOperators SimpleGraph

/-! ### 1. Rescaled Free Hamiltonian and Ground State (Eq. 818, line 820) -/

private theorem simpleGraphUndirEdges_compl {N : ℕ} (G : SimpleGraph (Fin N)) :
    simpleGraphUndirEdges Gᶜ = (simpleGraphUndirEdges G)ᶜ := by
  ext ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs; simp [SimpleGraph.compl_adj, hs]
private theorem natCard_edgeSet_add_compl {N : ℕ} (G : SimpleGraph (Fin N)) :
    Nat.card G.edgeSet + Nat.card Gᶜ.edgeSet = N.choose 2 := by
  rw [← card_simpleGraphUndirEdges, ← card_simpleGraphUndirEdges,
    simpleGraphUndirEdges_compl, Finset.card_add_card_compl, card_undirEdge]
private theorem natCard_edgeSet_le_choose_two {N : ℕ} (G : SimpleGraph (Fin N)) :
    Nat.card G.edgeSet ≤ N.choose 2 := by have := natCard_edgeSet_add_compl G; omega
private theorem natCard_edgeSet_eq_ncard {N : ℕ} (G : SimpleGraph (Fin N)) :
    Nat.card G.edgeSet = G.edgeSet.ncard := Nat.card_coe_set_eq G.edgeSet
private theorem simpleGraphEquivConfig_occupation_zero {N : ℕ} (G : SimpleGraph (Fin N)) :
    (occupationSets (simpleGraphEquivConfig N G)).part 0 = simpleGraphUndirEdges G := by
  ext e; simp
private theorem simpleGraphEquivConfig_occupation_one {N : ℕ} (G : SimpleGraph (Fin N)) :
    (occupationSets (simpleGraphEquivConfig N G)).part 1 = simpleGraphUndirEdges Gᶜ := by
  ext e; rw [mem_occupationSets_part, simpleGraphEquivConfig_apply_eq_one_iff,
    simpleGraphUndirEdges_compl, Finset.mem_compl, mem_simpleGraphUndirEdges]

/-- Rescaled free graph energy `H_0(G) = J * (E₀ n₀ + E₁ n₁)` for `D = 2` (Eq. 818). -/
noncomputable def freeGraphEnergy {N : ℕ} (J E₀ E₁ : ℝ) (G : SimpleGraph (Fin N)) : ℝ :=
  J * (E₀ * (Nat.card G.edgeSet : ℝ) + E₁ * (Nat.card Gᶜ.edgeSet : ℝ))
theorem freeGraphEnergy_def {N : ℕ} (J E₀ E₁ : ℝ) (G : SimpleGraph (Fin N)) :
    freeGraphEnergy J E₀ E₁ G =
      J * (E₀ * (Nat.card G.edgeSet : ℝ) + E₁ * (Nat.card Gᶜ.edgeSet : ℝ)) := by rfl
theorem freeGraphEnergy_eq_sub {N : ℕ} (J E₀ E₁ : ℝ) (G : SimpleGraph (Fin N)) :
    freeGraphEnergy J E₀ E₁ G = J * (E₀ * (Nat.card G.edgeSet : ℝ) +
      E₁ * ((N.choose 2 - Nat.card G.edgeSet : ℕ) : ℝ)) := by
  rw [freeGraphEnergy_def, show Nat.card Gᶜ.edgeSet = N.choose 2 - Nat.card G.edgeSet by
    have := natCard_edgeSet_add_compl G; omega]
theorem freeGraphEnergy_eq_linear {N : ℕ} (J E₀ E₁ : ℝ) (G : SimpleGraph (Fin N)) :
    freeGraphEnergy J E₀ E₁ G =
      J * E₁ * (N.choose 2 : ℝ) + J * (E₀ - E₁) * (Nat.card G.edgeSet : ℝ) := by
  rw [freeGraphEnergy_eq_sub, Nat.cast_sub (natCard_edgeSet_le_choose_two G)]; ring

/-- Eigenvalue action of `(J : ℂ) • freeMultigraphHam ![E₀, E₁]` on `|G, Gᶜ⟩` (Eq. 818). -/
theorem freeMultigraphHam_simpleGraphEquivConfig {N : ℕ} (J E₀ E₁ : ℝ) (G : SimpleGraph (Fin N)) :
    ((J : ℂ) • freeMultigraphHam ![E₀, E₁]) (undirKet (simpleGraphEquivConfig N G)) =
      (freeGraphEnergy J E₀ E₁ G : ℂ) • undirKet (simpleGraphEquivConfig N G) := by
  rw [LinearMap.smul_apply, freeMultigraphHam_undirKet, Fin.sum_univ_two,
    simpleGraphEquivConfig_occupation_zero, simpleGraphEquivConfig_occupation_one,
    card_simpleGraphUndirEdges, card_simpleGraphUndirEdges, smul_smul]; simp [freeGraphEnergy_def]
@[simp] theorem freeGraphEnergy_permSimpleGraph {N : ℕ} (J E₀ E₁ : ℝ) (π : Equiv.Perm (Fin N))
    (G : SimpleGraph (Fin N)) :
    freeGraphEnergy J E₀ E₁ (permSimpleGraph π G) = freeGraphEnergy J E₀ E₁ G := by
  rw [freeGraphEnergy_eq_sub, freeGraphEnergy_eq_sub, natCard_edgeSet_permSimpleGraph]
theorem freeGraphEnergy_top {N : ℕ} (J E₀ E₁ : ℝ) :
    freeGraphEnergy J E₀ E₁ (⊤ : SimpleGraph (Fin N)) = J * E₀ * (N.choose 2 : ℝ) := by
  have h := natCard_edgeSet_add_compl (⊤ : SimpleGraph (Fin N)); rw [compl_top] at h
  rw [freeGraphEnergy_eq_sub, show Nat.card (⊤ : SimpleGraph (Fin N)).edgeSet = N.choose 2 by
    simpa using h]; simp [mul_assoc]

/-- Ground-state lower bound: `J E₀ C(N, 2) ≤ H_0(G)` for `0 ≤ J` and `E₀ ≤ E₁` (line 820). -/
theorem freeGraphEnergy_ge_complete {N : ℕ} {J E₀ E₁ : ℝ} (hJ : 0 ≤ J) (hE : E₀ ≤ E₁)
    (G : SimpleGraph (Fin N)) : J * E₀ * (N.choose 2 : ℝ) ≤ freeGraphEnergy J E₀ E₁ G := by
  rw [freeGraphEnergy_def, show (N.choose 2 : ℝ) = (Nat.card G.edgeSet : ℝ) +
    (Nat.card Gᶜ.edgeSet : ℝ) by exact_mod_cast (natCard_edgeSet_add_compl G).symm]
  linarith [mul_nonneg (mul_nonneg hJ (sub_nonneg.mpr hE)) (Nat.cast_nonneg (Nat.card Gᶜ.edgeSet))]

/-- Unique ground state `|K_N, {}⟩`: for `0 < J` and `E₀ < E₁`, `H_0(G) = J E₀ C(N, 2)` iff
`G = ⊤` (line 820). -/
theorem freeGraphEnergy_eq_complete_iff {N : ℕ} {J E₀ E₁ : ℝ} (hJ : 0 < J) (hE : E₀ < E₁)
    (G : SimpleGraph (Fin N)) :
    freeGraphEnergy J E₀ E₁ G = J * E₀ * (N.choose 2 : ℝ) ↔ G = ⊤ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ freeGraphEnergy_top J E₀ E₁⟩
  rw [freeGraphEnergy_def, show (N.choose 2 : ℝ) = (Nat.card G.edgeSet : ℝ) +
    (Nat.card Gᶜ.edgeSet : ℝ) by exact_mod_cast (natCard_edgeSet_add_compl G).symm] at heq
  have hcard : Nat.card Gᶜ.edgeSet = 0 := by
    exact_mod_cast (mul_eq_zero.mp (by linarith :
      J * (E₁ - E₀) * (Nat.card Gᶜ.edgeSet : ℝ) = 0)).resolve_left
      (mul_ne_zero hJ.ne' (sub_pos.mpr hE).ne')
  rw [← card_simpleGraphUndirEdges, Finset.card_eq_zero] at hcard
  suffices hc : Gᶜ = ⊥ by simpa using congrArg Compl.compl hc
  ext u v; refine ⟨fun hadj ↦ False.elim ?_, False.elim⟩
  have hm : (⟨s(u, v), by simp [Gᶜ.ne_of_adj hadj]⟩ : UndirEdge N) ∈
      simpleGraphUndirEdges Gᶜ := by simpa [mem_simpleGraphUndirEdges] using hadj
  exact Finset.notMem_empty _ (hcard ▸ hm)

/-! ### 2. Labeled Partition Function and Thermodynamic Functions (Eqs. 822–833) -/

/-- Exact binomial-sum expansion of `Z^l_N` for the free Hamiltonian (Eq. 822). -/
theorem labeledPartitionFn_freeGraphEnergy_eq_sum (N : ℕ) (β J E₀ E₁ : ℝ) :
    labeledPartitionFn (N := N) β (freeGraphEnergy J E₀ E₁) =
      Real.exp (-β * J * E₁ * (N.choose 2 : ℝ)) *
        ∑ n₀ ∈ Finset.range (N.choose 2 + 1),
          ((N.choose 2).choose n₀ : ℝ) * Real.exp (-β * J * (E₀ - E₁) * (n₀ : ℝ)) := by
  classical
  rw [labeledPartitionFn_def, ← Finset.sum_fiberwise_of_maps_to (fun (G : SimpleGraph (Fin N)) _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (natCard_edgeSet_le_choose_two G))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₀ _ ↦ ?_
  trans ∑ _ ∈ Finset.univ.filter (fun G : SimpleGraph (Fin N) ↦ Nat.card G.edgeSet = n₀),
      Real.exp (-β * J * E₁ * (N.choose 2 : ℝ)) * Real.exp (-β * J * (E₀ - E₁) * (n₀ : ℝ))
  · refine Finset.sum_congr rfl fun G hG ↦ ?_
    rw [freeGraphEnergy_eq_linear, (Finset.mem_filter.mp hG).2, ← Real.exp_add]; congr 1; ring
  · have hnc := SimpleGraph.ncard_setOf_edgeSet_ncard_eq (V := Fin N) n₀
    rw [Fintype.card_fin] at hnc
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset, show ((Finset.univ.filter
      (fun G : SimpleGraph (Fin N) ↦ Nat.card G.edgeSet = n₀) : Finset _) : Set _) =
        {G : SimpleGraph (Fin N) | G.edgeSet.ncard = n₀} by
      ext G; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, natCard_edgeSet_eq_ncard], hnc]; ring

/-- Closed-form power evaluation of `Z^l_N` for the free Hamiltonian (Eq. 823). -/
theorem labeledPartitionFn_freeGraphEnergy_eq_pow (N : ℕ) (β J E₀ E₁ : ℝ) :
    labeledPartitionFn (N := N) β (freeGraphEnergy J E₀ E₁) =
      Real.exp (-β * J * E₁ * (N.choose 2 : ℝ)) *
        (1 + Real.exp (β * J * (E₁ - E₀))) ^ (N.choose 2) := by
  rw [labeledPartitionFn_freeGraphEnergy_eq_sum, add_comm 1 (Real.exp (β * J * (E₁ - E₀))), add_pow]
  congr 1; refine Finset.sum_congr rfl fun n₀ _ ↦ ?_
  rw [one_pow, mul_one, mul_comm, ← Real.exp_nat_mul]; congr 2; ring

/-- Single-edge partition-function power identity `Z^l_N = (e^{-β J E₀} + e^{-β J E₁})^{C(N,2)}`
(line 825). -/
theorem labeledPartitionFn_freeGraphEnergy_eq_single_edge_pow (N : ℕ) (β J E₀ E₁ : ℝ) :
    labeledPartitionFn (N := N) β (freeGraphEnergy J E₀ E₁) =
      (Real.exp (-β * J * E₀) + Real.exp (-β * J * E₁)) ^ (N.choose 2) := by
  rw [labeledPartitionFn_freeGraphEnergy_eq_pow,
    show Real.exp (-β * J * E₀) + Real.exp (-β * J * E₁) =
      Real.exp (-β * J * E₁) * (1 + Real.exp (β * J * (E₁ - E₀))) by
      rw [mul_add, mul_one, ← Real.exp_add, add_comm]; congr 2; ring,
    mul_pow, ← Real.exp_nat_mul]; congr 2; ring

/-- Product `β f` of inverse temperature and free energy per vertex for the free theory. -/
noncomputable def freeBetaMulFreeEnergy (N : ℕ) (β J E₀ E₁ : ℝ) : ℝ :=
  J * (((N : ℝ) - 1) / 2) * E₁ * β -
    (((N : ℝ) - 1) / 2) * Real.log (1 + Real.exp (β * J * (E₁ - E₀)))
theorem freeBetaMulFreeEnergy_def (N : ℕ) (β J E₀ E₁ : ℝ) :
    freeBetaMulFreeEnergy N β J E₀ E₁ = J * (((N : ℝ) - 1) / 2) * E₁ * β -
      (((N : ℝ) - 1) / 2) * Real.log (1 + Real.exp (β * J * (E₁ - E₀))) := by rfl
/-- Free energy per vertex `f = F / N` for the free theory (repaired Eq. 829). -/
noncomputable def freeEnergyPerVertex (N : ℕ) (β J E₀ E₁ : ℝ) : ℝ :=
  J * (((N : ℝ) - 1) / 2) * E₁ -
    (1 / β) * (((N : ℝ) - 1) / 2) * Real.log (1 + Real.exp (β * J * (E₁ - E₀)))
theorem freeEnergyPerVertex_def (N : ℕ) (β J E₀ E₁ : ℝ) :
    freeEnergyPerVertex N β J E₀ E₁ = J * (((N : ℝ) - 1) / 2) * E₁ -
      (1 / β) * (((N : ℝ) - 1) / 2) * Real.log (1 + Real.exp (β * J * (E₁ - E₀))) := by rfl
/-- Internal energy per vertex `u = U / N` for the free theory (Eq. 830). -/
noncomputable def internalEnergyPerVertex (N : ℕ) (β J E₀ E₁ : ℝ) : ℝ :=
  J * (((N : ℝ) - 1) / 2) * (E₁ - (E₁ - E₀) / (1 + Real.exp (-β * J * (E₁ - E₀))))
theorem internalEnergyPerVertex_def (N : ℕ) (β J E₀ E₁ : ℝ) :
    internalEnergyPerVertex N β J E₀ E₁ = J * (((N : ℝ) - 1) / 2) *
      (E₁ - (E₁ - E₀) / (1 + Real.exp (-β * J * (E₁ - E₀)))) := by rfl
/-- Specific heat per vertex `c = C / N` for the free theory (Eq. 831). -/
noncomputable def specificHeatPerVertex (N : ℕ) (β J E₀ E₁ : ℝ) : ℝ :=
  (((N : ℝ) - 1) / 2) * ((β * J * (E₁ - E₀)) / 2) ^ 2 *
    (Real.cosh ((β * J * (E₁ - E₀)) / 2))⁻¹ ^ 2
theorem specificHeatPerVertex_def (N : ℕ) (β J E₀ E₁ : ℝ) :
    specificHeatPerVertex N β J E₀ E₁ = (((N : ℝ) - 1) / 2) *
      ((β * J * (E₁ - E₀)) / 2) ^ 2 * (Real.cosh ((β * J * (E₁ - E₀)) / 2))⁻¹ ^ 2 := by rfl

private theorem choose_two_cast_eq {N : ℕ} (hN : 1 ≤ N) :
    (N.choose 2 : ℝ) = (N : ℝ) * (((N : ℝ) - 1) / 2) := by
  have hnat : 2 * N.choose 2 = N * (N - 1) := by
    rw [Nat.choose_two_right]; have := (Nat.even_mul_pred_self N).two_dvd; omega
  have hreal : (2 : ℝ) * (N.choose 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, hnat, Nat.cast_mul, Nat.cast_sub hN]; simp
  linarith

/-- Exact identity `-ln(Z^l_N) / N = freeBetaMulFreeEnergy N β J E₀ E₁` for `1 ≤ N`. -/
theorem neg_log_labeledPartitionFn_div_eq (N : ℕ) (hN : 1 ≤ N) (β J E₀ E₁ : ℝ) :
    -Real.log (labeledPartitionFn (N := N) β (freeGraphEnergy J E₀ E₁)) / (N : ℝ) =
      freeBetaMulFreeEnergy N β J E₀ E₁ := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [labeledPartitionFn_freeGraphEnergy_eq_pow,
    Real.log_mul (Real.exp_pos _).ne' (pow_pos (by positivity) _).ne',
    Real.log_exp, Real.log_pow, freeBetaMulFreeEnergy_def, choose_two_cast_eq hN]
  field_simp [hNne]; ring
/-- For `1 ≤ N` and `β ≠ 0`, `-ln(Z^l_N) / (β N) = freeEnergyPerVertex N β J E₀ E₁` (Eq. 829). -/
theorem neg_log_labeledPartitionFn_div_beta_mul_eq (N : ℕ) (hN : 1 ≤ N) {β : ℝ} (hβ : β ≠ 0)
    (J E₀ E₁ : ℝ) :
    -Real.log (labeledPartitionFn (N := N) β (freeGraphEnergy J E₀ E₁)) / (β * (N : ℝ)) =
      freeEnergyPerVertex N β J E₀ E₁ := by
  rw [div_mul_eq_div_div_swap, neg_log_labeledPartitionFn_div_eq N hN, freeBetaMulFreeEnergy_def,
    freeEnergyPerVertex_def]; field_simp [hβ]

private theorem analyticAt_log_one_add_exp_mul (β c : ℝ) :
    AnalyticAt ℝ (fun b ↦ Real.log (1 + Real.exp (b * c))) β :=
  (analyticAt_const.add (analyticAt_id.mul analyticAt_const).rexp).log (by dsimp; positivity)

/-- `freeBetaMulFreeEnergy`, `-ln(Z^l_N)/N`, `freeEnergyPerVertex`, `internalEnergyPerVertex`,
and `specificHeatPerVertex` are real-analytic and `C^∞` in `β` (line 826). -/
theorem analyticOnNhd_freeBetaMulFreeEnergy (N : ℕ) (J E₀ E₁ : ℝ) :
    AnalyticOnNhd ℝ (fun β ↦ freeBetaMulFreeEnergy N β J E₀ E₁) Set.univ := fun β _ ↦ by
  simp only [freeBetaMulFreeEnergy_def]
  have hlog := analyticAt_log_one_add_exp_mul β (J * (E₁ - E₀)); simp_rw [← mul_assoc] at hlog
  exact (analyticAt_const.mul analyticAt_id).sub (analyticAt_const.mul hlog)
theorem contDiff_freeBetaMulFreeEnergy (N : ℕ) (J E₀ E₁ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun β ↦ freeBetaMulFreeEnergy N β J E₀ E₁) :=
  (analyticOnNhd_freeBetaMulFreeEnergy N J E₀ E₁).contDiff
theorem analyticOnNhd_neg_log_labeledPartitionFn_div (N : ℕ) (J E₀ E₁ : ℝ) :
    AnalyticOnNhd ℝ (fun β ↦ -Real.log (labeledPartitionFn (N := N) β
      (freeGraphEnergy J E₀ E₁)) / (N : ℝ)) Set.univ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, div_zero]; exact analyticOnNhd_const
  · simp_rw [neg_log_labeledPartitionFn_div_eq N hN]
    exact analyticOnNhd_freeBetaMulFreeEnergy N J E₀ E₁
theorem contDiff_neg_log_labeledPartitionFn_div (N : ℕ) (J E₀ E₁ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun β ↦ -Real.log (labeledPartitionFn (N := N) β
      (freeGraphEnergy J E₀ E₁)) / (N : ℝ)) :=
  (analyticOnNhd_neg_log_labeledPartitionFn_div N J E₀ E₁).contDiff
theorem analyticOnNhd_freeEnergyPerVertex (N : ℕ) (J E₀ E₁ : ℝ) :
    AnalyticOnNhd ℝ (fun β ↦ freeEnergyPerVertex N β J E₀ E₁) {0}ᶜ := fun β hβ ↦ by
  simp only [freeEnergyPerVertex_def]
  have hlog := analyticAt_log_one_add_exp_mul β (J * (E₁ - E₀)); simp_rw [← mul_assoc] at hlog
  exact analyticAt_const.sub
    ((((analyticAt_const (v := (1 : ℝ))).div analyticAt_id hβ).mul analyticAt_const).mul hlog)
theorem contDiffOn_freeEnergyPerVertex (N : ℕ) (J E₀ E₁ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun β ↦ freeEnergyPerVertex N β J E₀ E₁) {0}ᶜ :=
  (analyticOnNhd_freeEnergyPerVertex N J E₀ E₁).contDiffOn isOpen_compl_singleton.uniqueDiffOn
theorem analyticOnNhd_internalEnergyPerVertex (N : ℕ) (J E₀ E₁ : ℝ) :
    AnalyticOnNhd ℝ (fun β ↦ internalEnergyPerVertex N β J E₀ E₁) Set.univ := fun β _ ↦ by
  simp only [internalEnergyPerVertex_def]
  have hexp : AnalyticAt ℝ (fun b ↦ 1 + Real.exp (-b * J * (E₁ - E₀))) β :=
    analyticAt_const.add ((analyticAt_id.neg.mul analyticAt_const).mul analyticAt_const).rexp
  exact analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.div hexp (by positivity)))
theorem analyticOnNhd_specificHeatPerVertex (N : ℕ) (J E₀ E₁ : ℝ) :
    AnalyticOnNhd ℝ (fun β ↦ specificHeatPerVertex N β J E₀ E₁) Set.univ := fun β _ ↦ by
  simp only [specificHeatPerVertex_def]
  have hlin : AnalyticAt ℝ (fun b ↦ b * J * (E₁ - E₀) / 2) β :=
    ((analyticAt_id.mul analyticAt_const).mul analyticAt_const).div analyticAt_const two_ne_zero
  have hcosh : AnalyticAt ℝ (fun b ↦ Real.cosh (b * J * (E₁ - E₀) / 2)) β := by
    simp_rw [Real.cosh_eq]; exact (hlin.rexp.add hlin.neg.rexp).div analyticAt_const two_ne_zero
  have hinv : AnalyticAt ℝ (fun b ↦ (Real.cosh (b * J * (E₁ - E₀) / 2))⁻¹ ^ 2) β := by
    simp_rw [inv_eq_one_div]; exact (analyticAt_const.div hcosh (Real.cosh_pos _).ne').pow 2
  exact (analyticAt_const.mul (hlin.pow 2)).mul hinv

private theorem hasDerivAt_freeBetaMulFreeEnergy (N : ℕ) (β J E₀ E₁ : ℝ) :
    HasDerivAt (fun b ↦ freeBetaMulFreeEnergy N b J E₀ E₁)
      (internalEnergyPerVertex N β J E₀ E₁) β := by
  let a : ℝ := J * (E₁ - E₀)
  have hexp : HasDerivAt (fun b ↦ 1 + Real.exp (b * a)) (a * Real.exp (β * a)) β := by
    simpa [mul_comm] using (((hasDerivAt_id β).mul_const a).exp).const_add 1
  have hsub := (by simpa using (hasDerivAt_id β).const_mul (J * (((N : ℝ) - 1) / 2) * E₁) :
      HasDerivAt (fun b ↦ J * (((N : ℝ) - 1) / 2) * E₁ * b) _ β).fun_sub
    ((hexp.log (by positivity)).const_mul (((N : ℝ) - 1) / 2))
  rw [show (fun b ↦ freeBetaMulFreeEnergy N b J E₀ E₁) = fun b ↦
      (J * (((N : ℝ) - 1) / 2) * E₁) * b - (((N : ℝ) - 1) / 2) * Real.log (1 + Real.exp (b * a))
    from funext fun b ↦ by simp only [freeBetaMulFreeEnergy_def, a, mul_assoc]]
  convert hsub using 1
  have hfrac : a * Real.exp (β * a) / (1 + Real.exp (β * a)) = a / (1 + Real.exp (-β * a)) := by
    rw [div_eq_div_iff (by positivity) (by positivity), mul_add, mul_one, mul_assoc a,
      ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]; ring
  rw [hfrac, internalEnergyPerVertex_def, show -β * J * (E₁ - E₀) = -β * a by simp only [a]; ring]
  simp only [a]; ring

/-- Exact derivative `∂/∂β (freeBetaMulFreeEnergy) = internalEnergyPerVertex` (Eq. 830). -/
theorem deriv_freeBetaMulFreeEnergy (N : ℕ) (β J E₀ E₁ : ℝ) :
    deriv (fun b ↦ freeBetaMulFreeEnergy N b J E₀ E₁) β = internalEnergyPerVertex N β J E₀ E₁ :=
  (hasDerivAt_freeBetaMulFreeEnergy N β J E₀ E₁).deriv
theorem deriv_neg_log_labeledPartitionFn_div {N : ℕ} (hN : 1 ≤ N) (β J E₀ E₁ : ℝ) :
    deriv (fun b ↦ -Real.log (labeledPartitionFn (N := N) b (freeGraphEnergy J E₀ E₁)) /
      (N : ℝ)) β = internalEnergyPerVertex N β J E₀ E₁ := by
  simp_rw [neg_log_labeledPartitionFn_div_eq N hN]; exact deriv_freeBetaMulFreeEnergy N β J E₀ E₁
theorem deriv_beta_mul_freeEnergyPerVertex (N : ℕ) {β : ℝ} (hβ : β ≠ 0) (J E₀ E₁ : ℝ) :
    deriv (fun b ↦ b * freeEnergyPerVertex N b J E₀ E₁) β =
      internalEnergyPerVertex N β J E₀ E₁ := by
  have hev : (fun b ↦ b * freeEnergyPerVertex N b J E₀ E₁) =ᶠ[nhds β]
      fun b ↦ freeBetaMulFreeEnergy N b J E₀ E₁ := by
    filter_upwards [isOpen_ne.mem_nhds hβ] with b hb
    rw [freeEnergyPerVertex_def, freeBetaMulFreeEnergy_def]; field_simp [hb]
  rw [hev.deriv_eq, deriv_freeBetaMulFreeEnergy]

/-- Canonical Boltzmann expectation identity `u = (1 / N) ∑_G H_0(G) P(G)` for `1 ≤ N`. -/
theorem internalEnergyPerVertex_eq_expectation {N : ℕ} (hN : 1 ≤ N) (β J E₀ E₁ : ℝ) :
    internalEnergyPerVertex N β J E₀ E₁ =
      (N : ℝ)⁻¹ * ∑ G : SimpleGraph (Fin N),
        freeGraphEnergy J E₀ E₁ G * labeledBoltzmannProb β (freeGraphEnergy J E₀ E₁) G := by
  have hZ : HasDerivAt (fun b ↦ labeledPartitionFn (N := N) b (freeGraphEnergy J E₀ E₁))
      (-∑ G : SimpleGraph (Fin N),
        freeGraphEnergy J E₀ E₁ G * Real.exp (-β * freeGraphEnergy J E₀ E₁ G)) β := by
    simp_rw [labeledPartitionFn_def, neg_mul]; rw [← Finset.sum_neg_distrib]
    exact HasDerivAt.fun_sum fun G _ ↦ by simpa [mul_neg, neg_mul, mul_comm] using
      ((hasDerivAt_id β).mul_const (-freeGraphEnergy J E₀ E₁ G)).exp
  have hlog := ((hZ.log (labeledPartitionFn_pos (N := N) β _).ne').neg.div_const (N : ℝ)).deriv
  simp only [Pi.neg_apply, labeledBoltzmannProb_def, ← Finset.sum_div, mul_div_assoc'] at hlog ⊢
  rw [← deriv_neg_log_labeledPartitionFn_div hN β J E₀ E₁, hlog]; ring

/-- Second-derivative specific-heat identity `-β² ∂²/∂β² (β f) = c` (Eq. 831). -/
theorem specificHeatPerVertex_eq_deriv (N : ℕ) (β J E₀ E₁ : ℝ) :
    -β ^ 2 * deriv (deriv (fun b ↦ freeBetaMulFreeEnergy N b J E₀ E₁)) β =
      specificHeatPerVertex N β J E₀ E₁ := by
  rw [show (deriv fun b ↦ freeBetaMulFreeEnergy N b J E₀ E₁) =
      fun b ↦ internalEnergyPerVertex N b J E₀ E₁ from
    funext fun b ↦ deriv_freeBetaMulFreeEnergy N b J E₀ E₁]
  let a : ℝ := J * (E₁ - E₀)
  have hden : HasDerivAt (fun b ↦ 1 + Real.exp (-(b * a))) (-a * Real.exp (-(β * a))) β := by
    simpa [mul_neg, neg_mul, mul_comm] using (((hasDerivAt_id β).mul_const (-a)).exp).const_add 1
  have hd := ((hasDerivAt_const β (J * (((N : ℝ) - 1) / 2) * E₁)).fun_sub
    ((hden.inv (by positivity)).const_mul (J * (((N : ℝ) - 1) / 2) * (E₁ - E₀)))).deriv
  simp only [Pi.inv_apply] at hd
  rw [show (fun b ↦ internalEnergyPerVertex N b J E₀ E₁) = fun b ↦ J * (((N : ℝ) - 1) / 2) * E₁
      - J * (((N : ℝ) - 1) / 2) * (E₁ - E₀) * (1 + Real.exp (-(b * a)))⁻¹ from funext fun b ↦ by
    simp only [internalEnergyPerVertex_def, a, div_eq_mul_inv, neg_mul, mul_assoc]; ring,
    hd, specificHeatPerVertex_def]
  set e := Real.exp (-(β * a / 2)); set c := Real.exp (β * a / 2) + Real.exp (-(β * a / 2))
  have he : e ≠ 0 := (Real.exp_pos _).ne'; have hc : c ≠ 0 := by positivity
  rw [show Real.cosh (β * J * (E₁ - E₀) / 2) = c / 2 by
      rw [Real.cosh_eq, show β * J * (E₁ - E₀) / 2 = β * a / 2 by simp only [a]; ring],
    show 1 + Real.exp (-(β * a)) = e * c by rw [mul_add, mul_comm e, ← Real.exp_add,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero]; congr 2; ring,
    show Real.exp (-(β * a)) = e ^ 2 by rw [← Real.exp_nat_mul]; congr 1; ring]
  field_simp [he, hc]; simp only [a]; ring
theorem specificHeatPerVertex_eq_deriv_partitionFn {N : ℕ} (hN : 1 ≤ N) (β J E₀ E₁ : ℝ) :
    -β ^ 2 * deriv (deriv (fun b ↦
      -Real.log (labeledPartitionFn (N := N) b (freeGraphEnergy J E₀ E₁)) / (N : ℝ))) β =
      specificHeatPerVertex N β J E₀ E₁ := by
  simp_rw [neg_log_labeledPartitionFn_div_eq N hN]; exact specificHeatPerVertex_eq_deriv N β J E₀ E₁

private theorem tendsto_nat_sub_one_inv :
    Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) - 1)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp
    (Filter.tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop)

/-- Thermodynamic limit `u → (E₀ + E₁) / 2` and `c → 0` for `J = 2 / (N - 1)` (line 833). -/
theorem tendsto_internalEnergyPerVertex_atTop (β E₀ E₁ : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ internalEnergyPerVertex N β (2 / ((N : ℝ) - 1)) E₀ E₁)
      Filter.atTop (nhds ((E₀ + E₁) / 2)) := by
  have harg : Filter.Tendsto (fun N : ℕ ↦ -β * (2 / ((N : ℝ) - 1)) * (E₁ - E₀))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_nat_sub_one_inv.const_mul (-2 * β * (E₁ - E₀))).congr fun N ↦ by ring
  have hden : Filter.Tendsto (fun N : ℕ ↦ 1 + Real.exp (-β * (2 / ((N : ℝ) - 1)) * (E₁ - E₀)))
      Filter.atTop (nhds 2) := by
    simpa only [Function.comp_def, Real.exp_zero, one_add_one_eq_two] using
      ((Real.continuous_exp.tendsto 0).comp harg).const_add 1
  rw [show (E₀ + E₁) / 2 = E₁ - (E₁ - E₀) / 2 by ring]
  refine ((tendsto_const_nhds (x := E₁)).sub
    ((tendsto_const_nhds (x := E₁ - E₀)).div hden (by norm_num))).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hne : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 1))
  simp only [Pi.div_apply, internalEnergyPerVertex_def]
  rw [show (2 / ((N : ℝ) - 1)) * (((N : ℝ) - 1) / 2) = 1 by field_simp [hne], one_mul]
theorem tendsto_specificHeatPerVertex_atTop (β E₀ E₁ : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ specificHeatPerVertex N β (2 / ((N : ℝ) - 1)) E₀ E₁)
      Filter.atTop (nhds 0) := by
  have harg : Filter.Tendsto (fun N : ℕ ↦ (β * (2 / ((N : ℝ) - 1)) * (E₁ - E₀)) / 2)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_nat_sub_one_inv.const_mul (β * (E₁ - E₀))).congr fun N ↦ by ring
  have hlim : Filter.Tendsto (fun N : ℕ ↦ ((2 : ℝ)⁻¹ * (β * (E₁ - E₀)) ^ 2) * ((N : ℝ) - 1)⁻¹ *
      (Real.cosh ((β * (2 / ((N : ℝ) - 1)) * (E₁ - E₀)) / 2))⁻¹ ^ 2)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_nat_sub_one_inv.const_mul ((2 : ℝ)⁻¹ * (β * (E₁ - E₀)) ^ 2)).mul
      ((((Real.continuous_cosh.tendsto 0).comp harg).inv₀ (by norm_num)).pow 2)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hne : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 1))
  simp only [specificHeatPerVertex_def]; field_simp [hne]
theorem thermoLimit_internalEnergy_eq_half_sub_iff (E₀ E₁ : ℝ) :
    (E₀ + E₁) / 2 = (E₁ - E₀) / 2 ↔ E₀ = 0 := by constructor <;> intro h <;> linarith

/-- Concrete `N = 4` counterexample to the `2 / (N - 1)` coefficient in Eq. (829). -/
theorem freeEnergyPerVertex_eq829_counterexample :
    -Real.log (labeledPartitionFn (N := 4) 1 (freeGraphEnergy 1 0 1)) / (1 * (4 : ℝ)) ≠
      1 * (((4 : ℝ) - 1) / 2) * 1 -
        (1 / 1) * (2 / ((4 : ℝ) - 1)) * Real.log (1 + Real.exp (1 * 1 * (1 - 0))) := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    neg_log_labeledPartitionFn_div_beta_mul_eq 4 (by omega) one_ne_zero 1 0 1,
    freeEnergyPerVertex_def]
  have hlog : 0 < Real.log (1 + Real.exp (1 * 1 * (1 - 0))) :=
    Real.log_pos (by linarith [Real.exp_pos (1 * 1 * (1 - 0))])
  intro h; rcases mul_eq_zero.mp (by linarith : (((4 : ℝ) - 1) / 2 - 2 / ((4 : ℝ) - 1)) *
    Real.log (1 + Real.exp (1 * 1 * (1 - 0))) = 0) with hc | hc <;> linarith
/-- Concrete `(E₀, E₁) = (1, 2)` counterexample to `u → ΔE / 2` in line 833. -/
theorem thermoLimit_line833_counterexample (β : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ internalEnergyPerVertex N β (2 / ((N : ℝ) - 1)) 1 2)
      Filter.atTop (nhds ((1 + 2 : ℝ) / 2)) ∧ ((1 + 2 : ℝ) / 2) ≠ (2 - 1 : ℝ) / 2 :=
  ⟨tendsto_internalEnergyPerVertex_atTop β 1 2, by norm_num⟩

/-! ### 3. Subgraph Expectation, `G(N, p)` Equivalence, and Largest Component (Eqs. 837–850) -/

/-- Edge-occupation probability `p = 1 / (1 + e^{-β J (E₁ - E₀)})` (Eq. 846). -/
noncomputable def freeEdgeProb (β J E₀ E₁ : ℝ) : ℝ := 1 / (1 + Real.exp (-β * J * (E₁ - E₀)))
theorem freeEdgeProb_def (β J E₀ E₁ : ℝ) :
    freeEdgeProb β J E₀ E₁ = 1 / (1 + Real.exp (-β * J * (E₁ - E₀))) := by rfl
theorem freeEdgeProb_pos (β J E₀ E₁ : ℝ) : 0 < freeEdgeProb β J E₀ E₁ := by
  rw [freeEdgeProb_def]; positivity
theorem freeEdgeProb_lt_one (β J E₀ E₁ : ℝ) : freeEdgeProb β J E₀ E₁ < 1 := by
  rw [freeEdgeProb_def, div_lt_one (by positivity)]; linarith [Real.exp_pos (-β * J * (E₁ - E₀))]

private theorem freeEdgeProb_eq_boltzmann (β J E₀ E₁ : ℝ) :
    freeEdgeProb β J E₀ E₁ =
      Real.exp (-β * J * E₀) / (Real.exp (-β * J * E₀) + Real.exp (-β * J * E₁)) := by
  rw [freeEdgeProb_def, show Real.exp (-β * J * E₁) = Real.exp (-β * J * E₀) *
      Real.exp (-β * J * (E₁ - E₀)) by rw [← Real.exp_add]; congr 1; ring, ← mul_one_add]
  symm
  simpa using mul_div_mul_left (1 : ℝ) (1 + Real.exp (-β * J * (E₁ - E₀)))
    (Real.exp_pos (-β * J * E₀)).ne'
private theorem one_sub_freeEdgeProb_eq_boltzmann (β J E₀ E₁ : ℝ) :
    1 - freeEdgeProb β J E₀ E₁ =
      Real.exp (-β * J * E₁) / (Real.exp (-β * J * E₀) + Real.exp (-β * J * E₁)) := by
  rw [freeEdgeProb_eq_boltzmann]
  have h : Real.exp (-β * J * E₀) + Real.exp (-β * J * E₁) ≠ 0 := by positivity
  field_simp [h]; ring

/-- `freeEdgeProb` bundled as a `unitInterval` parameter for `G(Fin N, p)`. -/
noncomputable def freeEdgeProbUnit (β J E₀ E₁ : ℝ) : unitInterval :=
  ⟨freeEdgeProb β J E₀ E₁, (freeEdgeProb_pos β J E₀ E₁).le, (freeEdgeProb_lt_one β J E₀ E₁).le⟩
@[simp] theorem coe_freeEdgeProbUnit (β J E₀ E₁ : ℝ) :
    (freeEdgeProbUnit β J E₀ E₁ : ℝ) = freeEdgeProb β J E₀ E₁ := by rfl

/-- For `0 ≤ β`, `0 ≤ J`, `E₀ ≤ E₁`, we have `p ∈ [1/2, 1)` and `1 - p ∈ (0, 1/2]` (line 850). -/
theorem freeEdgeProb_mem_Ico {β J E₀ E₁ : ℝ} (hβ : 0 ≤ β) (hJ : 0 ≤ J) (hE : E₀ ≤ E₁) :
    freeEdgeProb β J E₀ E₁ ∈ Set.Ico (1 / 2) 1 ∧
      1 - freeEdgeProb β J E₀ E₁ ∈ Set.Ioc 0 (1 / 2) := by
  have hexp : Real.exp (-β * J * (E₁ - E₀)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := mul_nonneg (mul_nonneg hβ hJ) (sub_nonneg.mpr hE); linarith)
  have hhalf : (1 / 2 : ℝ) ≤ freeEdgeProb β J E₀ E₁ := by
    rw [freeEdgeProb_def, one_div, one_div]
    exact (inv_le_inv₀ (by norm_num) (by positivity)).mpr (by linarith)
  exact ⟨⟨hhalf, freeEdgeProb_lt_one β J E₀ E₁⟩,
    ⟨sub_pos.mpr (freeEdgeProb_lt_one β J E₀ E₁), by linarith⟩⟩

/-- Distributional equivalence between the free canonical ensemble and Erdős–Rényi–Gilbert
`G(Fin N, p)` (Eqs. 843–846). -/
theorem binomialRandom_real_singleton_eq_labeledBoltzmannProb (N : ℕ) (β J E₀ E₁ : ℝ)
    (G : SimpleGraph (Fin N)) :
    (G(Fin N, freeEdgeProbUnit β J E₀ E₁)).real {G} =
      labeledBoltzmannProb β (freeGraphEnergy J E₀ E₁) G := by
  rw [SimpleGraph.binomialRandom_real_singleton, Fintype.card_fin, coe_freeEdgeProbUnit,
    labeledBoltzmannProb_def, labeledPartitionFn_freeGraphEnergy_eq_single_edge_pow,
    one_sub_freeEdgeProb_eq_boltzmann, freeEdgeProb_eq_boltzmann, div_pow, div_pow,
    ← natCard_edgeSet_eq_ncard]
  set n₀ : ℕ := Nat.card G.edgeSet; set n₁ : ℕ := N.choose 2 - n₀
  have hadd : n₀ + n₁ = N.choose 2 := Nat.add_sub_of_le (natCard_edgeSet_le_choose_two G)
  have hcompl : Nat.card Gᶜ.edgeSet = n₁ := by have := natCard_edgeSet_add_compl G; omega
  rw [freeGraphEnergy_def, hcompl, show -β * (J * (E₀ * (n₀ : ℝ) + E₁ * (n₁ : ℝ))) =
    (n₀ : ℝ) * (-β * J * E₀) + (n₁ : ℝ) * (-β * J * E₁) by ring, Real.exp_add,
    Real.exp_nat_mul, Real.exp_nat_mul, div_mul_div_comm, ← pow_add, hadd]

theorem integral_binomialRandom_freeEdgeProb {N : ℕ} (β J E₀ E₁ : ℝ)
    (f : SimpleGraph (Fin N) → ℝ) :
    ∫ G, f G ∂G(Fin N, freeEdgeProbUnit β J E₀ E₁) =
      ∑ G : SimpleGraph (Fin N), f G * labeledBoltzmannProb β (freeGraphEnergy J E₀ E₁) G := by
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [smul_eq_mul, mul_comm, ← binomialRandom_real_singleton_eq_labeledBoltzmannProb]

private theorem simpleGraphUndirEdges_mono {N : ℕ} {g G : SimpleGraph (Fin N)} (h : g ≤ G) :
    simpleGraphUndirEdges g ⊆ simpleGraphUndirEdges G := fun ⟨s, _⟩ he ↦ by
  induction s using Sym2.ind with | _ u v =>
    simpa [mem_simpleGraphUndirEdges] using h (by simpa [mem_simpleGraphUndirEdges] using he)

/-- Diagonal expectation value `⟨G, Gᶜ | ℐ^0_g | G, Gᶜ⟩` equals `1` iff `g ≤ G`. -/
theorem inner_undirKet_subgraphIndicator_zero {N : ℕ} (G g : SimpleGraph (Fin N)) :
    inner ℂ (undirKet (simpleGraphEquivConfig N G))
        (subgraphIndicator (0 : Fin 2) (simpleGraphUndirEdges g)
          (undirKet (simpleGraphEquivConfig N G))) =
      (let _ := Classical.propDecidable; if g ≤ G then (1 : ℂ) else 0) := by
  have hsub : simpleGraphUndirEdges g ⊆ (occupationSets (simpleGraphEquivConfig N G)).part 0 ↔
      g ≤ G := by
    rw [simpleGraphEquivConfig_occupation_zero]
    refine ⟨fun h u v huv ↦ ?_, simpleGraphUndirEdges_mono⟩
    have hm : (⟨s(u, v), by simp [g.ne_of_adj huv]⟩ : UndirEdge N) ∈
        simpleGraphUndirEdges g := by simpa [mem_simpleGraphUndirEdges] using huv
    simpa [mem_simpleGraphUndirEdges] using h hm
  rw [subgraphIndicator_undirKet]; dsimp only; split_ifs with h1 h2 h2
  · rw [inner_undirKet]; simp
  · exact absurd (hsub.mp h1) h2
  · exact absurd (hsub.mpr h2) h1
  · simp

/-- Quantum subgraph indicator expectation equals the sum of Boltzmann weights over `G ≥ g`
(Eq. 837). -/
theorem subgraphIndicator_expectation_eq_sum_le {N : ℕ} (β J E₀ E₁ : ℝ)
    (g : SimpleGraph (Fin N)) :
    (∑ G : SimpleGraph (Fin N),
      inner ℂ (undirKet (simpleGraphEquivConfig N G))
          (subgraphIndicator (0 : Fin 2) (simpleGraphUndirEdges g)
            (undirKet (simpleGraphEquivConfig N G))) *
        (labeledBoltzmannProb β (freeGraphEnergy J E₀ E₁) G : ℂ)) =
      ((let _ := Classical.propDecidable
        ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin N) ↦ g ≤ G),
          labeledBoltzmannProb β (freeGraphEnergy J E₀ E₁) G : ℝ) : ℂ) := by
  dsimp only
  classical
  let F := Finset.univ.filter (fun G : SimpleGraph (Fin N) ↦ g ≤ G)
  trans ∑ G : SimpleGraph (Fin N),
      if G ∈ F then (labeledBoltzmannProb β (freeGraphEnergy J E₀ E₁) G : ℂ) else 0
  · refine Finset.sum_congr rfl fun G _ ↦ ?_
    rw [inner_undirKet_subgraphIndicator_zero]; dsimp only; by_cases hgG : g ≤ G <;> simp [F, hgG]
  · rw [Finset.sum_ite_mem, Finset.univ_inter, ← Complex.ofReal_sum]
    exact congrArg Complex.ofReal (Finset.sum_congr (by ext G; simp [F]) fun _ _ ↦ rfl)

private def graphOfUndirEdges {N : ℕ} (T : Finset (UndirEdge N)) : SimpleGraph (Fin N) where
  Adj u v := ∃ h : u ≠ v, (⟨s(u, v), by simp [h]⟩ : UndirEdge N) ∈ T
  symm := ⟨fun _ _ ⟨h, he⟩ ↦ ⟨h.symm, by
    rw [show (⟨s(_, _), by simp [h.symm]⟩ : UndirEdge N) = ⟨s(_, _), by simp [h]⟩ from
      Subtype.ext Sym2.eq_swap]; exact he⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩
private theorem simpleGraphUndirEdges_graphOfUndirEdges {N : ℕ} (T : Finset (UndirEdge N)) :
    simpleGraphUndirEdges (graphOfUndirEdges T) = T := by
  ext ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs
    simp [mem_simpleGraphUndirEdges, graphOfUndirEdges, hs]
private theorem graphOfUndirEdges_simpleGraphUndirEdges {N : ℕ} (G : SimpleGraph (Fin N)) :
    graphOfUndirEdges (simpleGraphUndirEdges G) = G := by
  ext u v; by_cases huv : u = v <;> simp [graphOfUndirEdges, mem_simpleGraphUndirEdges, huv]
private theorem natCard_le_edgeSet_eq {N : ℕ} (g : SimpleGraph (Fin N)) (m : ℕ) :
    Nat.card {G : SimpleGraph (Fin N) // g ≤ G ∧ Nat.card G.edgeSet = Nat.card g.edgeSet + m} =
      (N.choose 2 - Nat.card g.edgeSet).choose m := by
  classical
  let E_c : Finset (UndirEdge N) := (simpleGraphUndirEdges g)ᶜ
  have hEc_card : E_c.card = N.choose 2 - Nat.card g.edgeSet := by
    rw [Finset.card_compl, card_undirEdge, card_simpleGraphUndirEdges]
  have hdisj : ∀ S ∈ Finset.powersetCard m E_c, Disjoint (simpleGraphUndirEdges g) S :=
    fun S hS ↦ Finset.disjoint_left.mpr fun e he heS ↦
      Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hS).1 heS) he
  rw [← hEc_card, ← Finset.card_powersetCard m E_c, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨G, hgG, hcard⟩ ↦ ⟨simpleGraphUndirEdges G \ simpleGraphUndirEdges g, by
        rw [Finset.mem_powersetCard, Finset.card_sdiff_of_subset (simpleGraphUndirEdges_mono hgG),
          card_simpleGraphUndirEdges, card_simpleGraphUndirEdges, hcard]
        exact ⟨fun e he ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp he).2, by omega⟩⟩
      invFun := fun ⟨S, hS⟩ ↦ ⟨graphOfUndirEdges (simpleGraphUndirEdges g ∪ S),
        fun _ _ huv ↦ ⟨g.ne_of_adj huv, Finset.mem_union_left _
          (by simpa [mem_simpleGraphUndirEdges] using huv)⟩,
        by rw [← card_simpleGraphUndirEdges, simpleGraphUndirEdges_graphOfUndirEdges,
          Finset.card_union_of_disjoint (hdisj S hS), card_simpleGraphUndirEdges,
          (Finset.mem_powersetCard.mp hS).2]⟩
      left_inv := fun ⟨G, hgG, _⟩ ↦ Subtype.ext (by
        dsimp only; rw [Finset.union_sdiff_of_subset (simpleGraphUndirEdges_mono hgG),
          graphOfUndirEdges_simpleGraphUndirEdges])
      right_inv := fun ⟨S, hS⟩ ↦ Subtype.ext (by
        dsimp only; rw [simpleGraphUndirEdges_graphOfUndirEdges,
          Finset.union_sdiff_cancel_left (hdisj S hS)]) }

/-- Repaired Eq. (839): grouping `G ≥ g` by `m = |E_G| - |E_g| ∈ {0, ..., C(N, 2) - |E_g|}`. -/
theorem sum_le_labeledBoltzmannProb_eq_sum_range {N : ℕ} (β J E₀ E₁ : ℝ)
    (g : SimpleGraph (Fin N)) :
    (let _ := Classical.propDecidable
      ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin N) ↦ g ≤ G),
        labeledBoltzmannProb β (freeGraphEnergy J E₀ E₁) G) =
      (labeledPartitionFn (N := N) β (freeGraphEnergy J E₀ E₁))⁻¹ *
        ∑ m ∈ Finset.range (N.choose 2 - Nat.card g.edgeSet + 1),
          ((N.choose 2 - Nat.card g.edgeSet).choose m : ℝ) *
            Real.exp (-β * J * (((Nat.card g.edgeSet + m : ℕ) : ℝ) * E₀ +
              ((N.choose 2 - Nat.card g.edgeSet - m : ℕ) : ℝ) * E₁)) := by
  dsimp only
  classical
  let F := Finset.univ.filter (fun G : SimpleGraph (Fin N) ↦ g ≤ G)
  refine (Finset.sum_congr (s₂ := F) (by ext G; simp [F]) fun _ _ ↦ rfl).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (fun G _ ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.sub_le_sub_right (natCard_edgeSet_le_choose_two G) _))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let S := Finset.univ.filter (fun G : SimpleGraph (Fin N) ↦
    g ≤ G ∧ Nat.card G.edgeSet = Nat.card g.edgeSet + m)
  have hfib : F.filter (fun G ↦ Nat.card G.edgeSet - Nat.card g.edgeSet = m) = S := by
    ext G; simp only [F, S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hgG, hm⟩ ↦ ⟨hgG, ?_⟩, fun ⟨hgG, hm⟩ ↦ ⟨hgG, by omega⟩⟩
    have := Finset.card_le_card (simpleGraphUndirEdges_mono hgG)
    rw [card_simpleGraphUndirEdges, card_simpleGraphUndirEdges] at this; omega
  rw [hfib]
  trans ∑ _ ∈ S, (labeledPartitionFn (N := N) β (freeGraphEnergy J E₀ E₁))⁻¹ *
      Real.exp (-β * J * (((Nat.card g.edgeSet + m : ℕ) : ℝ) * E₀ +
        ((N.choose 2 - Nat.card g.edgeSet - m : ℕ) : ℝ) * E₁))
  · refine Finset.sum_congr rfl fun G hG ↦ ?_
    rw [labeledBoltzmannProb_def, div_eq_inv_mul, freeGraphEnergy_eq_sub,
      (Finset.mem_filter.mp hG).2.2, Nat.sub_add_eq]; congr 2; ring_nf
  · rw [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      natCard_le_edgeSet_eq g m]; ring

/-- Repaired Eq. (841): subgraph probability equals `freeEdgeProb ^ |E_g|`. -/
theorem sum_le_labeledBoltzmannProb_eq_pow {N : ℕ} (β J E₀ E₁ : ℝ) (g : SimpleGraph (Fin N)) :
    (let _ := Classical.propDecidable
      ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin N) ↦ g ≤ G),
        labeledBoltzmannProb β (freeGraphEnergy J E₀ E₁) G) =
      freeEdgeProb β J E₀ E₁ ^ Nat.card g.edgeSet := by
  dsimp only
  classical
  let F := Finset.univ.filter (fun G : SimpleGraph (Fin N) ↦ g ≤ G)
  refine (Finset.sum_congr (s₂ := F) (by ext G; simp [F]) fun G _ ↦
    (binomialRandom_real_singleton_eq_labeledBoltzmannProb N β J E₀ E₁ G).symm).trans ?_
  rw [show (∑ G ∈ F, (G(Fin N, freeEdgeProbUnit β J E₀ E₁)).real {G}) =
      (G(Fin N, freeEdgeProbUnit β J E₀ E₁)).real {G | g ≤ G} by
      rw [show {G : SimpleGraph (Fin N) | g ≤ G} = (F : Set (SimpleGraph (Fin N))) by
        ext G; simp [F], MeasureTheory.measureReal_def, ← MeasureTheory.sum_measure_singleton,
        ENNReal.toReal_sum fun _ _ ↦ MeasureTheory.measure_ne_top _ _]; rfl,
    SimpleGraph.binomialRandom_real_le _ g.edgeSet.toFinite, coe_freeEdgeProbUnit,
    natCard_edgeSet_eq_ncard]

/-- Quantum subgraph expectation agrees with `G(Fin N, p)` inclusion probability (Eqs. 841, 846). -/
theorem subgraphIndicator_expectation_eq_binomialRandom_real_le {N : ℕ} (β J E₀ E₁ : ℝ)
    (g : SimpleGraph (Fin N)) :
    (∑ G : SimpleGraph (Fin N),
      (inner ℂ (undirKet (simpleGraphEquivConfig N G))
          (subgraphIndicator (0 : Fin 2) (simpleGraphUndirEdges g)
            (undirKet (simpleGraphEquivConfig N G)))).re *
        labeledBoltzmannProb β (freeGraphEnergy J E₀ E₁) G) =
      (G(Fin N, freeEdgeProbUnit β J E₀ E₁)).real {G | g ≤ G} := by
  have h1 := congrArg Complex.re (subgraphIndicator_expectation_eq_sum_le β J E₀ E₁ g)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, sum_le_labeledBoltzmannProb_eq_pow, natCard_edgeSet_eq_ncard] at h1
  rw [h1, ← coe_freeEdgeProbUnit β J E₀ E₁,
    ← SimpleGraph.binomialRandom_real_le _ g.edgeSet.toFinite]

/-- Concrete `N = 2, g = ⊤` counterexamples to Eq. (839) and Eq. (841). -/
theorem subgraphIndicator_eq839_counterexample :
    let g : SimpleGraph (Fin 2) := ⊤
    (labeledPartitionFn (N := 2) 1 (freeGraphEnergy 1 0 1))⁻¹ *
        ∑ m ∈ Finset.Icc (Nat.card g.edgeSet) ((2 : ℕ).choose 2),
          (((2 : ℕ).choose 2 - Nat.card g.edgeSet).choose m : ℝ) *
            Real.exp (-1 * 1 * (((Nat.card g.edgeSet + m : ℕ) : ℝ) * 0 +
              (((2 : ℕ).choose 2 - Nat.card g.edgeSet - m : ℕ) : ℝ) * 1)) ≠
      freeEdgeProb 1 1 0 1 ^ Nat.card g.edgeSet := by
  intro g
  have hcard : Nat.card g.edgeSet = 1 := by
    simpa [g, compl_top] using natCard_edgeSet_add_compl (⊤ : SimpleGraph (Fin 2))
  rw [hcard, show ∑ m ∈ Finset.Icc 1 ((2 : ℕ).choose 2),
      (((2 : ℕ).choose 2 - 1).choose m : ℝ) * Real.exp (-1 * 1 *
        (((1 + m : ℕ) : ℝ) * 0 + (((2 : ℕ).choose 2 - 1 - m : ℕ) : ℝ) * 1)) = 0 by
    simp [Nat.choose], mul_zero, pow_one]
  exact (freeEdgeProb_pos 1 1 0 1).ne
theorem subgraphIndicator_eq841_counterexample :
    let g : SimpleGraph (Fin 2) := ⊤
    (Real.exp (-1 * (1 - 0)) + 1)⁻¹ ^ Nat.card g.edgeSet ≠
      freeEdgeProb 1 2 0 1 ^ Nat.card g.edgeSet := by
  intro g
  have hcard : Nat.card g.edgeSet = 1 := by
    simpa [g, compl_top] using natCard_edgeSet_add_compl (⊤ : SimpleGraph (Fin 2))
  rw [hcard, pow_one, pow_one, freeEdgeProb_def, one_div]; intro heq
  have harg := Real.exp_injective
    (by linarith [inv_injective heq] : Real.exp (-1 * (1 - 0)) = Real.exp (-1 * 2 * (1 - 0)))
  norm_num at harg

/-- Maximum vertex cardinality `|S₁|` of a connected component of `Gᶜ` (line 850). -/
noncomputable def largestCompSize {N : ℕ} (G : SimpleGraph (Fin N)) : ℕ := by
  classical
  let _ : Fintype Gᶜ.ConnectedComponent := Fintype.ofFinite _
  exact (Finset.univ : Finset Gᶜ.ConnectedComponent).sup (fun c ↦ Nat.card c.supp)
/-- Connected-component fraction `s₁ = |S₁| / N` of `Gᶜ` (`0` when `N = 0`, line 850). -/
noncomputable def largestCompFrac {N : ℕ} (G : SimpleGraph (Fin N)) : ℝ :=
  (largestCompSize G : ℝ) / (N : ℝ)
theorem largestCompFrac_def {N : ℕ} (G : SimpleGraph (Fin N)) :
    largestCompFrac G = (largestCompSize G : ℝ) / (N : ℝ) := by rfl
theorem largestCompFrac_nonneg {N : ℕ} (G : SimpleGraph (Fin N)) : 0 ≤ largestCompFrac G := by
  rw [largestCompFrac_def]; positivity
theorem largestCompFrac_le_one {N : ℕ} (G : SimpleGraph (Fin N)) : largestCompFrac G ≤ 1 := by
  rw [largestCompFrac_def]; refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg N)
  exact_mod_cast (by
    classical
    let _ : Fintype Gᶜ.ConnectedComponent := Fintype.ofFinite _
    change (Finset.univ : Finset Gᶜ.ConnectedComponent).sup (fun c ↦ Nat.card c.supp) ≤ N
    exact Finset.sup_le fun c _ ↦
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq (Nat.card_fin N))

/-- Susceptibility `χ_{s₁} = β N (⟨s₁²⟩ - ⟨s₁⟩²)` of `s₁` (line 850). -/
noncomputable def largestCompSusceptibility (N : ℕ) (β J E₀ E₁ : ℝ) : ℝ :=
  β * (N : ℝ) *
    ((∑ G : SimpleGraph (Fin N),
        (largestCompFrac G) ^ 2 * labeledBoltzmannProb β (freeGraphEnergy J E₀ E₁) G) -
      (∑ G : SimpleGraph (Fin N),
        largestCompFrac G * labeledBoltzmannProb β (freeGraphEnergy J E₀ E₁) G) ^ 2)
theorem largestCompSusceptibility_def (N : ℕ) (β J E₀ E₁ : ℝ) :
    largestCompSusceptibility N β J E₀ E₁ = β * (N : ℝ) *
      ((∑ G : SimpleGraph (Fin N),
          (largestCompFrac G) ^ 2 * labeledBoltzmannProb β (freeGraphEnergy J E₀ E₁) G) -
        (∑ G : SimpleGraph (Fin N),
          largestCompFrac G * labeledBoltzmannProb β (freeGraphEnergy J E₀ E₁) G) ^ 2) := by rfl
theorem largestCompSusceptibility_nonneg {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (J E₀ E₁ : ℝ) :
    0 ≤ largestCompSusceptibility N β J E₀ E₁ := by
  rw [largestCompSusceptibility_def]; refine mul_nonneg (mul_nonneg hβ (Nat.cast_nonneg N)) ?_
  let μ := ∑ G : SimpleGraph (Fin N),
    largestCompFrac G * labeledBoltzmannProb β (freeGraphEnergy J E₀ E₁) G
  have hvar : 0 ≤ ∑ G : SimpleGraph (Fin N),
      (largestCompFrac G - μ) ^ 2 * labeledBoltzmannProb β (freeGraphEnergy J E₀ E₁) G :=
    Finset.sum_nonneg fun G _ ↦ mul_nonneg (sq_nonneg _) (labeledBoltzmannProb_pos β _ G).le
  have hsq (x : ℝ) : (x - μ) ^ 2 = x ^ 2 - 2 * μ * x + μ ^ 2 := by ring
  have hexp : ∑ G : SimpleGraph (Fin N),
      (largestCompFrac G - μ) ^ 2 * labeledBoltzmannProb β (freeGraphEnergy J E₀ E₁) G =
      (∑ G : SimpleGraph (Fin N),
        (largestCompFrac G) ^ 2 * labeledBoltzmannProb β (freeGraphEnergy J E₀ E₁) G) - μ ^ 2 := by
    simp_rw [hsq, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_labeledBoltzmannProb, mul_one, mul_assoc, ← Finset.mul_sum]
    change _ - 2 * (μ * μ) + μ ^ 2 = _; ring
  linarith
theorem largestCompSusceptibility_eq_integral (N : ℕ) (β J E₀ E₁ : ℝ) :
    largestCompSusceptibility N β J E₀ E₁ = β * (N : ℝ) *
      ((∫ G, (largestCompFrac G) ^ 2 ∂G(Fin N, freeEdgeProbUnit β J E₀ E₁)) -
        (∫ G, largestCompFrac G ∂G(Fin N, freeEdgeProbUnit β J E₀ E₁)) ^ 2) := by
  rw [largestCompSusceptibility_def, integral_binomialRandom_freeEdgeProb,
    integral_binomialRandom_freeEdgeProb]
theorem analyticOnNhd_largestCompSusceptibility (N : ℕ) (J E₀ E₁ : ℝ) :
    AnalyticOnNhd ℝ (fun β ↦ largestCompSusceptibility N β J E₀ E₁) Set.univ := fun β _ ↦ by
  simp only [largestCompSusceptibility_def, labeledBoltzmannProb_def, labeledPartitionFn_def]
  have hexp (G : SimpleGraph (Fin N)) :
      AnalyticAt ℝ (fun b ↦ Real.exp (-b * freeGraphEnergy J E₀ E₁ G)) β :=
    (analyticAt_id.neg.mul analyticAt_const).rexp
  have hZ : AnalyticAt ℝ
      (fun b ↦ ∑ H : SimpleGraph (Fin N), Real.exp (-b * freeGraphEnergy J E₀ E₁ H)) β := by
    convert Finset.analyticAt_sum Finset.univ fun H _ ↦ hexp H using 1; ext b; simp
  have hZne : (∑ H : SimpleGraph (Fin N), Real.exp (-β * freeGraphEnergy J E₀ E₁ H)) ≠ 0 :=
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⊥, Finset.mem_univ _⟩).ne'
  have hsum (w : SimpleGraph (Fin N) → ℝ) : AnalyticAt ℝ (fun b ↦ ∑ G : SimpleGraph (Fin N),
      w G * (Real.exp (-b * freeGraphEnergy J E₀ E₁ G) /
        ∑ H : SimpleGraph (Fin N), Real.exp (-b * freeGraphEnergy J E₀ E₁ H))) β := by
    convert Finset.analyticAt_sum Finset.univ fun G _ ↦
      (analyticAt_const (v := w G)).mul ((hexp G).div hZ hZne) using 1; ext b; simp
  exact (analyticAt_id.mul analyticAt_const).mul
    ((hsum (fun G ↦ (largestCompFrac G) ^ 2)).sub ((hsum largestCompFrac).pow 2))

/-! ### 4. Unlabeled Free Partition Function and Pólya Enumeration (Eqs. 855–867) -/
section UnlabeledPolya
attribute [local instance] simpleGraphMulAction

/-- Number `D(N, m)` of unlabeled simple graphs on `N` vertices with `m` edges (line 857). -/
noncomputable def unlabeledGraphCount (N m : ℕ) : ℕ :=
  Nat.card {G_u : UnlabeledSimpleGraph N // Nat.card G_u.out.edgeSet = m}
theorem unlabeledGraphCount_def (N m : ℕ) :
    unlabeledGraphCount N m =
      Nat.card {G_u : UnlabeledSimpleGraph N // Nat.card G_u.out.edgeSet = m} := by rfl

/-- Burnside formula `D(N, m) = (1 / N!) ∑_{g_l^m} |Γ(g_l^m)|` (Eq. 859). -/
theorem unlabeledGraphCount_eq_sum_aut (N m : ℕ) :
    (unlabeledGraphCount N m : ℝ) = (N.factorial : ℝ)⁻¹ *
      ∑ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin N) ↦ Nat.card G.edgeSet = m),
        (Nat.card (simpleGraphAutSubgroup G) : ℝ) := by
  classical
  let T := Finset.univ.filter (fun G_u : UnlabeledSimpleGraph N ↦ Nat.card G_u.out.edgeSet = m)
  let S := Finset.univ.filter (fun G : SimpleGraph (Fin N) ↦ Nat.card G.edgeSet = m)
  have hmaps : ∀ G ∈ S, toUnlabeledSimpleGraph G ∈ T := fun G hG ↦ by
    obtain ⟨_, hπ⟩ := toUnlabeledSimpleGraph_eq_iff.mp
      (toUnlabeledSimpleGraph_out (toUnlabeledSimpleGraph G))
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hG
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, ← hπ,
      natCard_edgeSet_permSimpleGraph, hG]
  trans ∑ G_u ∈ T, ∑ G ∈ Finset.univ.filter (fun G ↦ toUnlabeledSimpleGraph G = G_u),
      (Nat.card (simpleGraphAutSubgroup G) : ℝ) / (N.factorial : ℝ)
  · rw [unlabeledGraphCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype,
      ← nsmul_one, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun G_u _ ↦ (sum_fiber_aut_div_factorial G_u).symm
  · simp_rw [← Finset.sum_div]; rw [div_eq_mul_inv, mul_comm]; congr 1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun G_u hGu ↦ Finset.sum_congr (Finset.ext fun G ↦ ?_)
      fun _ _ ↦ rfl
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hGu ⊢
    refine ⟨fun h ↦ ?_, And.right⟩
    obtain ⟨_, hπ⟩ := toUnlabeledSimpleGraph_eq_iff.mp
      (h.trans (toUnlabeledSimpleGraph_out G_u).symm)
    exact ⟨by rw [← hπ, natCard_edgeSet_permSimpleGraph, hGu], h⟩

/-- Unlabeled free partition sum `Z^u_N = e^{-β J E₁ C(N,2)} ∑_m D(N, m) e^{β J m (E₁ - E₀)}`
(Eq. 855). -/
theorem unlabeledPartitionFn_freeGraphEnergy_eq_sum (N : ℕ) (β J E₀ E₁ : ℝ) :
    unlabeledPartitionFn β
        (MulAction.orbitWeight (freeGraphEnergy (N := N) J E₀ E₁)
          (freeGraphEnergy_permSimpleGraph J E₀ E₁)) =
      Real.exp (-β * J * E₁ * (N.choose 2 : ℝ)) *
        ∑ m ∈ Finset.range (N.choose 2 + 1),
          (unlabeledGraphCount N m : ℝ) * Real.exp (β * J * (m : ℝ) * (E₁ - E₀)) := by
  classical
  rw [show unlabeledPartitionFn β (MulAction.orbitWeight (freeGraphEnergy (N := N) J E₀ E₁)
      (freeGraphEnergy_permSimpleGraph J E₀ E₁)) = ∑ G_u : UnlabeledSimpleGraph N,
      Real.exp (-β * MulAction.orbitWeight (freeGraphEnergy (N := N) J E₀ E₁)
        (freeGraphEnergy_permSimpleGraph J E₀ E₁) G_u) from unlabeledPartitionFn_def _ _,
    ← Finset.sum_fiberwise_of_maps_to (fun (G_u : UnlabeledSimpleGraph N) _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (natCard_edgeSet_le_choose_two G_u.out))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  trans ∑ _ ∈ Finset.univ.filter
      (fun G_u : UnlabeledSimpleGraph N ↦ Nat.card G_u.out.edgeSet = m),
      Real.exp (-β * J * E₁ * (N.choose 2 : ℝ)) * Real.exp (β * J * (m : ℝ) * (E₁ - E₀))
  · refine Finset.sum_congr rfl fun G_u hGu ↦ ?_
    have hcard : Nat.card (Quotient.out G_u).edgeSet = m := (Finset.mem_filter.mp hGu).2
    rw [(MulAction.orbitWeight_out (freeGraphEnergy (N := N) J E₀ E₁)
        (freeGraphEnergy_permSimpleGraph J E₀ E₁) G_u).symm,
      freeGraphEnergy_eq_linear, hcard, ← Real.exp_add]; congr 1; ring
  · rw [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      ← unlabeledGraphCount_def]; ring

/-- Multiplicative action of `Equiv.Perm (Fin N)` on `UndirEdge N` via `permUndirEdge`. -/
@[expose, instance_reducible]
def undirEdgeMulAction (N : ℕ) : MulAction (Equiv.Perm (Fin N)) (UndirEdge N) where
  smul := permUndirEdge; one_smul := permUndirEdge_one; mul_smul := permUndirEdge_mul

private noncomputable def simpleGraphEquivEdgeBool (N : ℕ) :
    SimpleGraph (Fin N) ≃ (UndirEdge N → Bool) where
  toFun G e := by classical exact decide (e.1 ∈ G.edgeSet)
  invFun f := graphOfUndirEdges (Finset.univ.filter fun e ↦ f e = true)
  left_inv G := by
    ext u v; by_cases huv : u = v <;> simp [graphOfUndirEdges, huv, decide_eq_true_eq]
  right_inv f := by
    ext ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs; simp [graphOfUndirEdges, hs]
private theorem simpleGraphEquivEdgeBool_perm {N : ℕ} (π : Equiv.Perm (Fin N))
    (G : SimpleGraph (Fin N)) :
    let _ : MulAction (Equiv.Perm (Fin N)) (UndirEdge N) := undirEdgeMulAction N
    let _ : MulAction (Equiv.Perm (Fin N)) (UndirEdge N → Bool) := arrowAction
    simpleGraphEquivEdgeBool N (permSimpleGraph π G) = π • simpleGraphEquivEdgeBool N G := by
  ext e
  classical
  change decide (e.1 ∈ (permSimpleGraph π G).edgeSet) =
    decide ((permUndirEdge π⁻¹ e).1 ∈ G.edgeSet)
  simp [← simpleGraphEquivConfig_apply_eq_zero_iff, simpleGraphEquivConfig_perm,
    permUndirConfig_apply]
private theorem card_filter_simpleGraphEquivEdgeBool {N : ℕ} (G : SimpleGraph (Fin N)) :
    (Finset.univ.filter fun e : UndirEdge N ↦ simpleGraphEquivEdgeBool N G e = true).card =
      Nat.card G.edgeSet := by
  classical
  rw [← card_simpleGraphUndirEdges]
  congr 1; ext e; simp [simpleGraphEquivEdgeBool, mem_simpleGraphUndirEdges]

/-- Pólya enumeration theorem for unlabeled graphs `∑_{m=0}^{C(N,2)} D(N, m) x^m =
Z_{S^{(2)}_N}(1 + x)` (Eq. 863). -/
theorem sum_range_unlabeledGraphCount_mul_pow (N : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) :
    let _ : MulAction (Equiv.Perm (Fin N)) (UndirEdge N) := undirEdgeMulAction N
    ∑ m ∈ Finset.range (N.choose 2 + 1), (unlabeledGraphCount N m : R) * x ^ m =
      cycleIndex (Equiv.Perm (Fin N)) (UndirEdge N) (fun k ↦ 1 + x ^ k) := by
  dsimp only
  let _ : MulAction (Equiv.Perm (Fin N)) (UndirEdge N) := undirEdgeMulAction N
  let _ : MulAction (Equiv.Perm (Fin N)) (UndirEdge N → Bool) := arrowAction
  have hp := sum_range_natCard_bool_orbit_eq_cycleIndex
    (Equiv.Perm (Fin N)) (UndirEdge N) x
  dsimp only at hp; rw [card_undirEdge] at hp; rw [← hp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; congr 2
  let e := simpleGraphEquivEdgeBool N
  let eQ : UnlabeledSimpleGraph N ≃
      MulAction.orbitRel.Quotient (Equiv.Perm (Fin N)) (UndirEdge N → Bool) :=
    Quotient.congr e fun G₁ G₂ ↦ by
      simp only [MulAction.orbitRel_apply]
      exact ⟨fun ⟨π, hπ⟩ ↦ ⟨π, by
          change permSimpleGraph π G₂ = G₁ at hπ; change π • e G₂ = e G₁
          rw [← hπ, simpleGraphEquivEdgeBool_perm]⟩,
        fun ⟨π, hπ⟩ ↦ ⟨π, e.injective (by
          change e (permSimpleGraph π G₂) = e G₁; change π • e G₂ = e G₁ at hπ
          rw [simpleGraphEquivEdgeBool_perm, hπ])⟩⟩
  refine Nat.card_congr (Equiv.subtypeEquiv eQ fun G_u ↦ ?_)
  induction G_u using Quotient.inductionOn' with | _ G =>
    obtain ⟨_, hπ⟩ := toUnlabeledSimpleGraph_eq_iff.mp
      (toUnlabeledSimpleGraph_out (toUnlabeledSimpleGraph G))
    change Nat.card (toUnlabeledSimpleGraph G).out.edgeSet = m ↔
      MulAction.orbitWeight _ card_filter_true_arrowAction_eq
        (Quotient.mk'' (e G)) = m
    rw [show Nat.card (toUnlabeledSimpleGraph G).out.edgeSet = Nat.card G.edgeSet by
        rw [← hπ, natCard_edgeSet_permSimpleGraph],
      MulAction.orbitWeight_mk'', card_filter_simpleGraphEquivEdgeBool]

/-- Cycle-index evaluation of the unlabeled free partition function (Eq. 867). -/
theorem unlabeledPartitionFn_freeGraphEnergy_eq_cycleIndex (N : ℕ) (β J E₀ E₁ : ℝ) :
    let _ : MulAction (Equiv.Perm (Fin N)) (UndirEdge N) := undirEdgeMulAction N
    unlabeledPartitionFn β
        (MulAction.orbitWeight (freeGraphEnergy (N := N) J E₀ E₁)
          (freeGraphEnergy_permSimpleGraph J E₀ E₁)) =
      Real.exp (-β * J * E₁ * (N.choose 2 : ℝ)) *
        cycleIndex (Equiv.Perm (Fin N)) (UndirEdge N)
          (fun k ↦ 1 + Real.exp ((k : ℝ) * β * J * (E₁ - E₀))) := by
  dsimp only; let _ : MulAction (Equiv.Perm (Fin N)) (UndirEdge N) := undirEdgeMulAction N
  have hp := sum_range_unlabeledGraphCount_mul_pow N (Real.exp (β * J * (E₁ - E₀)))
  dsimp only at hp
  simp only [unlabeledPartitionFn_freeGraphEnergy_eq_sum,
    show ∀ m : ℕ, β * J * (m : ℝ) * (E₁ - E₀) = (m : ℝ) * (β * J * (E₁ - E₀)) by intro; ring,
    show ∀ k : ℕ, (k : ℝ) * β * J * (E₁ - E₀) = (k : ℝ) * (β * J * (E₁ - E₀)) by intro; ring,
    Real.exp_nat_mul]
  rw [hp]
end UnlabeledPolya
end Papers.arxiv_2509_08296

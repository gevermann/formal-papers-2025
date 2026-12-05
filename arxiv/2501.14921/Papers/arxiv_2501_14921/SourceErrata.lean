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

public import Papers.arxiv_2501_14921.CRTLatticeIndexCode

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Source Discrepancy Counterexamples (Section IV)

This module proves under standard Lean axioms three self-contained counterexample theorems
witnessing repairable (Case-1) discrepancies in Section IV of Juliana G. F. Souza and
Sueli I. R. Costa, *"Achieving uniform side information gain with multilevel lattice codes over the
ring of integers"* (`arXiv:2501.14921v1`), each satisfying all standing assumptions of the paper
(distinct prime moduli $p_1, \dots, p_r$, common component code rank $0 < k < n$, and proper
nonempty side-information subset $S$):
1. **Literal sum sublattice** (`erratum_literal_sum_sublattice_counterexample`): taking
   $\Lambda_{S^c}^{\mathrm{lit}} = \sum_{j \in S^c} \Lambda_A(\mathcal{C}_j)$ literally without
   CRT Bézout weights $x_j m_j$ fails sublattice inclusion $\Lambda_{S^c}^{\mathrm{lit}} \le
   \Lambda_{\pi_A}(\mathcal{C})$, fails the covolume relation
   $\mathrm{vol}(\Lambda_{S^c}^{\mathrm{lit}}) = (\prod_{j \in S} p_j^{k_j}) \mathrm{vol}(\Lambda)$,
   and violates $d_0 \le d_{\min}(\Lambda_{S^c}^{\mathrm{lit}})$. The sharp CRT-weighted subcode
   lattice `crtSubcodeLattice` repaired in `CRTLatticeIndexCode.lean` satisfies all three
   properties.
2. **Proof of Proposition 1 (ii) scaling identity** (`erratum_prop1_proof_scaling_counterexample`):
   the intermediate identity $\Lambda_A((\prod_{j \in S} p_j)\mathcal{C}) =
   (\prod_{j \in S} p_j)\Lambda_{S^c}$ and its claimed minimum-distance equality
   $d_{\min}(\Lambda_A((\prod_{j \in S} p_j)\mathcal{C})) = (\prod_{j \in S} p_j) d_0$ both fail,
   whereas the conclusion $d_S \le (\prod_{j \in S} p_j) d_0$ holds via the sharp inclusion
   $(\prod_{j \in S} p_j)\Lambda \le \Lambda_{S^c}$ (`CRTLatticeIndexCode.lean`).
3. **Section IV.B intermediate logarithmic exponent**
   (`erratum_sec4b_log_exponent_counterexample`): the intermediate inequality
   $\log_{10}(d_S / d_0) \le \log_{10}(\prod_{j \in S} p_j^{k/n})$ fails whenever $k < n$ and
   $d_S / d_0 = \prod_{j \in S} p_j$, whereas the sharp bound
   $\log_{10}(d_S / d_0) \le \log_{10}(\prod_{j \in S} p_j)$ (`logb_ten_crtSubcodeMinDist_div_le`)
   recovers equation (6) directly.

## Main declarations
- `erratum_literal_sum_sublattice_counterexample`
- `erratum_prop1_proof_scaling_counterexample`
- `erratum_sec4b_log_exponent_counterexample`

## Source correspondence
Corresponds to `main.tex` (`arXiv:2501.14921v1`), Section IV.A
(lines 341, 353, 362, 364–368) and Section IV.B (line 399).

## Source discrepancy notes
All three intermediate discrepancies are documented collegially under `## Formalization Notes` in
`Papers/arxiv_2501_14921/README.md` and repaired in
`Papers/arxiv_2501_14921/CRTLatticeIndexCode.lean`.
-/

public section
noncomputable section

namespace Papers.arxiv_2501_14921

open EuclideanGeometry Function MeasureTheory Metric Module Set Submodule
open scoped BigOperators Pointwise RealInnerProductSpace Topology

private theorem nontrivial_euclideanSpace_two :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
  ⟨0, EuclideanSpace.single 0 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; simp at h0⟩

/-- Helper: in `Fin 2`, a function $z : \mathrm{Fin}\ 2 \to \mathbb{Z}$ is nonzero iff
$z\ 0 \ne 0 \lor z\ 1 \ne 0$. -/
private theorem fin2_ne_zero_iff {z : Fin 2 → ℤ} : z ≠ 0 ↔ z 0 ≠ 0 ∨ z 1 ≠ 0 := by
  constructor
  · intro hz; by_contra! h; apply hz; ext i; fin_cases i <;> [exact h.1; exact h.2]
  · rintro (h | h) h0 <;> exact h (congrFun h0 _)

/-- Helper: squared norm of `intToEuclidean z` on `Fin 2` equals $(z\ 0)^2 + (z\ 1)^2$. -/
private theorem norm_intToEuclidean_fin2_sq (z : Fin 2 → ℤ) :
    ‖intToEuclidean z‖ ^ 2 = (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2 := by
  rw [norm_intToEuclidean_sq, Fin.sum_univ_two]

/-- Helper: if $d$ divides a nonzero integer $a$, then $d^2 \le a^2$. -/
private theorem sq_ge_of_dvd_ne_zero {d a : ℤ} (ha : a ≠ 0) (hdvd : d ∣ a) :
    d ^ 2 ≤ a ^ 2 := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : k ≠ 0 := fun h ↦ ha (by simp [h])
  have hk1 : 1 ≤ k ^ 2 := by have := sq_pos_of_ne_zero hk; omega
  nlinarith [sq_nonneg d]

/-- Helper: distinct primes $p_0 \ne p_1$ give a prime, injective `Fin 2 → ℕ` tuple. -/
private theorem fin2_prime_injective {p₀ p₁ : ℕ} (hp₀ : Nat.Prime p₀) (hp₁ : Nat.Prime p₁)
    (hne : p₀ ≠ p₁) :
    (∀ j : Fin 2, Nat.Prime (![p₀, p₁] j)) ∧ Function.Injective ![p₀, p₁] := by
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases j
    · exact hp₀
    · exact hp₁
  · fin_cases i <;> fin_cases j
    · rfl
    · exact (hne hij).elim
    · exact (hne hij.symm).elim
    · rfl

/-- Helper: a single-generator code in `(Fin 2 → ZMod (p j))` whose 0-th coordinate is `1` has
dimension `1` over `ZMod (p j)` whenever `p j` is prime. -/
private theorem fin2_span_finrank_one {p : Fin 2 → ℕ} (hp : ∀ j : Fin 2, Nat.Prime (p j))
    (g : Fin 2 → Fin 2 → ℤ) (hg0 : ∀ j : Fin 2, g j 0 = 1) (j : Fin 2) :
    Module.finrank (ZMod (p j))
      (Submodule.span (ZMod (p j)) {fun i : Fin 2 ↦ (g j i : ZMod (p j))}) = 1 := by
  have : Fact (Nat.Prime (p j)) := ⟨hp j⟩
  refine finrank_span_singleton fun h ↦ ?_
  have h0 := congrFun h 0
  rw [hg0 j, Int.cast_one] at h0
  exact one_ne_zero h0

/-- Counterexample showing that defining the receiver sublattice as the unweighted literal sum
$\sum_{j \in S^c} \Lambda_A(\mathcal{C}_j)$ violates sublattice inclusion in
$\Lambda_{\pi_A}(\mathcal{C})$, the covolume relation
$\mathrm{vol}(\Lambda_{S^c}) = (\prod_{j \in S} p_j^{k_j}) \mathrm{vol}(\Lambda)$, and the
minimum-distance monotonicity $d_0 \le d_S$ under all standing assumptions ($p_j$ distinct primes,
common rank $0 < k < n$, and proper nonempty $S$). -/
theorem erratum_literal_sum_sublattice_counterexample :
    ∃ (r n k : ℕ) (p : Fin r → ℕ)
      (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)),
      (∀ j : Fin r, Nat.Prime (p j)) ∧
      Function.Injective p ∧
      0 < k ∧ k < n ∧
      (∀ j : Fin r, Module.finrank (ZMod (p j)) (C j) = k) ∧
      S.Nonempty ∧ Sᶜ.Nonempty ∧
      ¬ ((⨆ j ∈ Sᶜ, constructionALattice (C j)) ≤ constructionPiALattice p C) ∧
      ZLattice.covolume (⨆ j ∈ Sᶜ, constructionALattice (C j)) ≠
        (∏ j ∈ S, (p j : ℝ) ^ Module.finrank (ZMod (p j)) (C j)) *
          ZLattice.covolume (constructionPiALattice p C) ∧
      ZLattice.minNorm (⨆ j ∈ Sᶜ, constructionALattice (C j)) <
        ZLattice.minNorm (constructionPiALattice p C) := by
  let p : Fin 2 → ℕ := ![2, 3]
  let g : Fin 2 → Fin 2 → ℤ := ![![1, 0], ![1, 1]]
  let C : ∀ j : Fin 2, Submodule (ZMod (p j)) (Fin 2 → ZMod (p j)) := fun j ↦
    Submodule.span (ZMod (p j)) {fun i ↦ (g j i : ZMod (p j))}
  let S : Finset (Fin 2) := {1}
  obtain ⟨hp, hinj⟩ := fin2_prime_injective (by decide : Nat.Prime 2) (by decide : Nat.Prime 3)
    (by decide)
  have : ∀ j : Fin 2, NeZero (p j) := neZero_of_prime hp
  have hrank : ∀ j : Fin 2, Module.finrank (ZMod (p j)) (C j) = 1 :=
    fin2_span_finrank_one hp g (fun j ↦ by fin_cases j <;> rfl)
  have hS_ne : S.Nonempty := Finset.singleton_nonempty 1
  have hSc_eq : Sᶜ = ({0} : Finset (Fin 2)) := by decide
  have hSc_ne : Sᶜ.Nonempty := by rw [hSc_eq]; exact Finset.singleton_nonempty 0
  have hlit_eq : (⨆ j ∈ Sᶜ, constructionALattice (C j)) = constructionALattice (C 0) := by
    rw [hSc_eq]; simp
  have hx0_mem : intToEuclidean ![1, 0] ∈ constructionALattice (C 0) := by
    rw [intToEuclidean_mem_constructionALattice_iff]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hnot_le : ¬ ((⨆ j ∈ Sᶜ, constructionALattice (C j)) ≤ constructionPiALattice p C) := by
    rw [hlit_eq]; intro hle
    have hx_pi := hle hx0_mem
    rw [mem_constructionPiALattice_iff] at hx_pi
    obtain ⟨z, hz, hzeq⟩ := hx_pi
    have hz_eq : z = ![1, 0] := intToEuclidean_injective hzeq
    subst hz_eq
    have hz1 := hz 1
    rw [Submodule.mem_span_singleton] at hz1
    obtain ⟨a, ha⟩ := hz1
    let a' : ZMod 3 := a
    have h0' : a' = 1 := by
      have := congrFun ha 0; change a' * (1 : ZMod 3) = (1 : ZMod 3) at this; simpa using this
    have h1' : a' = 0 := by
      have := congrFun ha 1; change a' * (1 : ZMod 3) = (0 : ZMod 3) at this; simpa using this
    rw [h1'] at h0'; exact (by decide : (0 : ZMod 3) ≠ 1) h0'
  have hcov_ne : ZLattice.covolume (⨆ j ∈ Sᶜ, constructionALattice (C j)) ≠
      (∏ j ∈ S, (p j : ℝ) ^ Module.finrank (ZMod (p j)) (C j)) *
        ZLattice.covolume (constructionPiALattice p C) := by
    rw [hlit_eq, covolume_constructionALattice,
      covolume_constructionPiALattice (pairwise_coprime_of_prime_injective hp hinj) C]
    have hcard0 : Nat.card (C 0) = 2 := by
      rw [card_component_code_eq_pow_finrank (hp 0) (C 0), hrank 0]; simp
    have hcard1 : Nat.card (C 1) = 3 := by
      rw [card_component_code_eq_pow_finrank (hp 1) (C 1), hrank 1]; simp
    have hprod : prodMod p = 6 := by rw [prodMod_def, Fin.prod_univ_two]; norm_num [p]
    rw [Fin.prod_univ_two, Finset.prod_singleton, hcard0, hcard1, hprod, hrank 1]
    norm_num [p]
  have hmin_lt : ZLattice.minNorm (⨆ j ∈ Sᶜ, constructionALattice (C j)) <
      ZLattice.minNorm (constructionPiALattice p C) := by
    have := nontrivial_euclideanSpace_two
    rw [hlit_eq]
    have hle1 : ZLattice.minNorm (constructionALattice (C 0)) ≤ 1 := by
      have hx_ne : intToEuclidean ![1, 0] ≠ 0 := by
        rw [Ne, intToEuclidean_eq_zero]; exact fun h ↦ by simpa using congrFun h 0
      have hnorm : ‖intToEuclidean ![1, 0]‖ = 1 := by
        have hsq : ‖intToEuclidean ![1, 0]‖ ^ 2 = 1 := by
          rw [norm_intToEuclidean_fin2_sq]; norm_num
        nlinarith [norm_nonneg (intToEuclidean ![1, 0])]
      exact (ZLattice.minNorm_le_norm hx0_mem hx_ne).trans_eq hnorm
    have hgt1 : 1 < ZLattice.minNorm (constructionPiALattice p C) := by
      obtain ⟨v, hv_mem, hv_ne, hv_norm⟩ :=
        ZLattice.exists_mem_ne_zero_norm_eq_minNorm (constructionPiALattice p C)
      rw [← hv_norm]
      obtain ⟨z, hz, rfl⟩ := mem_constructionPiALattice_iff.mp hv_mem
      have hz_ne : z ≠ 0 := fun h ↦ hv_ne (by simp [h])
      have hdvd2 : (2 : ℤ) ∣ z 1 := by
        have hz0 := hz 0
        rw [Submodule.mem_span_singleton] at hz0
        obtain ⟨a, ha⟩ := hz0
        let a' : ZMod 2 := a
        have h1 : (0 : ZMod 2) = (z 1 : ZMod 2) := by
          have := congrFun ha 1
          change a' * (0 : ZMod 2) = (z 1 : ZMod 2) at this
          simpa using this
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (z 1) 2).mp h1.symm
      have hdvd3 : (3 : ℤ) ∣ z 0 - z 1 := by
        have hz1 := hz 1
        rw [Submodule.mem_span_singleton] at hz1
        obtain ⟨b, hb⟩ := hz1
        let b' : ZMod 3 := b
        have h0' : b' = (z 0 : ZMod 3) := by
          have := congrFun hb 0
          change b' * (1 : ZMod 3) = (z 0 : ZMod 3) at this
          simpa using this
        have h1' : b' = (z 1 : ZMod 3) := by
          have := congrFun hb 1
          change b' * (1 : ZMod 3) = (z 1 : ZMod 3) at this
          simpa using this
        have hsub : ((z 0 - z 1 : ℤ) : ZMod 3) = 0 := by
          rw [Int.cast_sub, ← h0', ← h1', sub_self]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (z 0 - z 1) 3).mp hsub
      have hsq_ge2 : (2 : ℤ) ≤ (z 0) ^ 2 + (z 1) ^ 2 := by
        by_cases h0 : z 0 = 0
        · have h1 : z 1 ≠ 0 := (fin2_ne_zero_iff.mp hz_ne).resolve_left (not_not.mpr h0)
          have := sq_ge_of_dvd_ne_zero h1 hdvd2
          nlinarith
        · by_cases h1 : z 1 = 0
          · rw [h1, sub_zero] at hdvd3
            have := sq_ge_of_dvd_ne_zero h0 hdvd3
            nlinarith
          · have h0sq : 1 ≤ (z 0) ^ 2 := by have := sq_pos_of_ne_zero h0; omega
            have h1sq : 1 ≤ (z 1) ^ 2 := by have := sq_pos_of_ne_zero h1; omega
            linarith
      have hnorm_sq : (2 : ℝ) ≤ ‖intToEuclidean z‖ ^ 2 := by
        rw [norm_intToEuclidean_fin2_sq]; exact_mod_cast hsq_ge2
      nlinarith [norm_nonneg (intToEuclidean z)]
    linarith
  exact ⟨2, 2, 1, p, C, S, hp, hinj, by norm_num, by norm_num, hrank, hS_ne, hSc_ne,
    hnot_le, hcov_ne, hmin_lt⟩

/-- Counterexample showing that the intermediate scaling identity
$\Lambda_A((\prod_{j \in S} p_j)\mathcal{C}) = (\prod_{j \in S} p_j)\Lambda_{S^c}$ and the
associated minimum-distance equality
$d_{\min}(\Lambda_A((\prod_{j \in S} p_j)\mathcal{C})) = (\prod_{j \in S} p_j) d_0$ both fail
under all standing assumptions ($p_j$ distinct primes, common rank $0 < k < n$, and proper
nonempty $S$). -/
theorem erratum_prop1_proof_scaling_counterexample :
    ∃ (r n k : ℕ) (p : Fin r → ℕ)
      (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)),
      (∀ j : Fin r, Nat.Prime (p j)) ∧
      Function.Injective p ∧
      0 < k ∧ k < n ∧
      (∀ j : Fin r, Module.finrank (ZMod (p j)) (C j) = k) ∧
      S.Nonempty ∧ Sᶜ.Nonempty ∧
      constructionALattice ((subProdMod p S : ZMod (prodMod p)) • crtCode p C) ≠
        (subProdMod p S : ℝ) • crtSubcodeLattice p C S ∧
      ZLattice.minNorm
          (constructionALattice ((subProdMod p S : ZMod (prodMod p)) • crtCode p C)) ≠
        (subProdMod p S : ℝ) * crtMinDist p C := by
  let p : Fin 2 → ℕ := ![2, 5]
  let g : Fin 2 → Fin 2 → ℤ := ![![1, 1], ![1, 2]]
  let C : ∀ j : Fin 2, Submodule (ZMod (p j)) (Fin 2 → ZMod (p j)) := fun j ↦
    Submodule.span (ZMod (p j)) {fun i ↦ (g j i : ZMod (p j))}
  let S : Finset (Fin 2) := {0}
  obtain ⟨hp, hinj⟩ := fin2_prime_injective (by decide : Nat.Prime 2) (by decide : Nat.Prime 5)
    (by decide)
  have : ∀ j : Fin 2, NeZero (p j) := neZero_of_prime hp
  have hcop : Pairwise (Nat.Coprime on p) := pairwise_coprime_of_prime_injective hp hinj
  have hrank : ∀ j : Fin 2, Module.finrank (ZMod (p j)) (C j) = 1 :=
    fin2_span_finrank_one hp g (fun j ↦ by fin_cases j <;> rfl)
  have hS_ne : S.Nonempty := Finset.singleton_nonempty 0
  have hSc_eq : Sᶜ = ({1} : Finset (Fin 2)) := by decide
  have hSc_ne : Sᶜ.Nonempty := by rw [hSc_eq]; exact Finset.singleton_nonempty 1
  have hpS : subProdMod p S = 2 := by rw [subProdMod_def, Finset.prod_singleton]; rfl
  have hlhs_eq :
      constructionALattice ((subProdMod p S : ZMod (prodMod p)) • crtCode p C) =
        crtSubcodeLattice p C S := by
    rw [smul_subProdMod_crtCode_eq_crtSubcodeZero hcop C S, crtSubcodeLattice_def]
  have hlat_ne :
      constructionALattice ((subProdMod p S : ZMod (prodMod p)) • crtCode p C) ≠
        (subProdMod p S : ℝ) • crtSubcodeLattice p C S := by
    rw [hlhs_eq]
    intro heq
    have hcov := congrArg ZLattice.covolume heq
    have hcov_pos : 0 < ZLattice.covolume (crtSubcodeLattice p C S) :=
      ZLattice.covolume_pos (crtSubcodeLattice p C S) volume
    have hcov_smul : ZLattice.covolume ((subProdMod p S : ℝ) • crtSubcodeLattice p C S) =
        (subProdMod p S : ℝ) ^ 2 * ZLattice.covolume (crtSubcodeLattice p C S) := by
      have hpS_pos : (0 : ℝ) < (subProdMod p S : ℝ) := by rw [hpS]; norm_num
      simp [abs_of_pos hpS_pos]
    rw [hcov_smul, hpS] at hcov
    norm_num at hcov
    linarith
  have hmin_ne :
      ZLattice.minNorm
          (constructionALattice ((subProdMod p S : ZMod (prodMod p)) • crtCode p C)) ≠
        (subProdMod p S : ℝ) * crtMinDist p C := by
    have := nontrivial_euclideanSpace_two
    rw [hlhs_eq]
    have hle_sqrt20 : ZLattice.minNorm (crtSubcodeLattice p C S) ^ 2 ≤ 20 := by
      have hv_mem : intToEuclidean ![2, 4] ∈ crtSubcodeLattice p C S := by
        rw [crtSubcodeLattice_def, intToEuclidean_mem_constructionALattice_iff,
          mem_crtSubcodeZero_iff]
        refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · have hj0 : j = 0 := Finset.mem_singleton.mp hj
          subst hj0; rw [crtProj_intCast]; ext i; fin_cases i <;> decide
        · have hj1 : j = 1 := Finset.mem_singleton.mp (hSc_eq ▸ Finset.mem_compl.mpr hj)
          subst hj1; rw [crtProj_intCast]
          rw [Submodule.mem_span_singleton]
          refine ⟨2, ?_⟩; ext i; fin_cases i <;> decide
      have hv_ne : intToEuclidean ![2, 4] ≠ 0 := by
        rw [Ne, intToEuclidean_eq_zero]; exact fun h ↦ by simpa using congrFun h 0
      have hle := ZLattice.minNorm_le_norm hv_mem hv_ne
      have hnorm_sq : ‖intToEuclidean ![2, 4]‖ ^ 2 = 20 := by
        rw [norm_intToEuclidean_fin2_sq]; norm_num
      nlinarith [ZLattice.minNorm_nonneg (crtSubcodeLattice p C S),
        norm_nonneg (intToEuclidean ![2, 4])]
    have hd0_sq_ge10 : 10 ≤ crtMinDist p C ^ 2 := by
      rw [crtMinDist_def]
      obtain ⟨v, hv_mem, hv_ne, hv_norm⟩ :=
        ZLattice.exists_mem_ne_zero_norm_eq_minNorm (constructionPiALattice p C)
      rw [← hv_norm]
      obtain ⟨z, hz, rfl⟩ := mem_constructionPiALattice_iff.mp hv_mem
      have hz_ne : z ≠ 0 := fun h ↦ hv_ne (by simp [h])
      have hdvd2 : (2 : ℤ) ∣ (z 0) ^ 2 + (z 1) ^ 2 := by
        have hz0 := hz 0
        rw [Submodule.mem_span_singleton] at hz0
        obtain ⟨a, ha⟩ := hz0
        let a' : ZMod 2 := a
        have h0' : a' = (z 0 : ZMod 2) := by
          have := congrFun ha 0
          change a' * (1 : ZMod 2) = (z 0 : ZMod 2) at this
          simpa using this
        have h1' : a' = (z 1 : ZMod 2) := by
          have := congrFun ha 1
          change a' * (1 : ZMod 2) = (z 1 : ZMod 2) at this
          simpa using this
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd ((z 0) ^ 2 + (z 1) ^ 2) 2).mp ?_
        push_cast; rw [← h0', ← h1']
        have h2 : (2 : ZMod 2) = 0 := rfl
        linear_combination a' ^ 2 * h2
      have hdvd5 : (5 : ℤ) ∣ (z 0) ^ 2 + (z 1) ^ 2 := by
        have hz1 := hz 1
        rw [Submodule.mem_span_singleton] at hz1
        obtain ⟨b, hb⟩ := hz1
        let b' : ZMod 5 := b
        have h0' : b' = (z 0 : ZMod 5) := by
          have := congrFun hb 0
          change b' * (1 : ZMod 5) = (z 0 : ZMod 5) at this
          simpa using this
        have h1' : b' * 2 = (z 1 : ZMod 5) := by
          have := congrFun hb 1
          change b' * (2 : ZMod 5) = (z 1 : ZMod 5) at this
          exact this
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd ((z 0) ^ 2 + (z 1) ^ 2) 5).mp ?_
        push_cast; rw [← h0', ← h1']
        have h5 : (5 : ZMod 5) = 0 := rfl
        linear_combination b' ^ 2 * h5
      have hdvd10 : (10 : ℤ) ∣ (z 0) ^ 2 + (z 1) ^ 2 := by
        have hcop25 : Nat.Coprime 2 5 := by decide
        have h2n : 2 ∣ ((z 0) ^ 2 + (z 1) ^ 2).natAbs := Int.natCast_dvd.mp hdvd2
        have h5n : 5 ∣ ((z 0) ^ 2 + (z 1) ^ 2).natAbs := Int.natCast_dvd.mp hdvd5
        exact Int.natCast_dvd.mpr (by simpa using hcop25.mul_dvd_of_dvd_of_dvd h2n h5n)
      have hpos : (0 : ℤ) < (z 0) ^ 2 + (z 1) ^ 2 := by
        rcases fin2_ne_zero_iff.mp hz_ne with h0 | h1
        · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (z 1)]
        · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (z 0)]
      have hge10 : (10 : ℤ) ≤ (z 0) ^ 2 + (z 1) ^ 2 := Int.le_of_dvd hpos hdvd10
      rw [norm_intToEuclidean_fin2_sq]
      exact_mod_cast hge10
    intro heq
    rw [heq, hpS] at hle_sqrt20
    norm_num at hle_sqrt20
    nlinarith
  exact ⟨2, 2, 1, p, C, S, hp, hinj, by norm_num, by norm_num, hrank, hS_ne, hSc_ne,
    hlat_ne, hmin_ne⟩

/-- Counterexample showing that the intermediate logarithmic inequality
$\log_{10}(d_S / d_0) \le \log_{10}\left(\left(\prod_{j \in S} p_j\right)^{k / n}\right)$
fails for a same-rank CRT lattice index code with $0 < k < n$ (achieving $d_0 = 1$ and
$d_S = \prod_{j \in S} p_j$), whereas the sharp inequality
$\log_{10}(d_S / d_0) \le \log_{10}\left(\prod_{j \in S} p_j\right)$ holds. -/
theorem erratum_sec4b_log_exponent_counterexample :
    ∃ (r n k : ℕ) (p : Fin r → ℕ)
      (C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j))) (S : Finset (Fin r)),
      (∀ j : Fin r, Nat.Prime (p j)) ∧
      Function.Injective p ∧
      0 < k ∧ k < n ∧
      (∀ j : Fin r, Module.finrank (ZMod (p j)) (C j) = k) ∧
      S.Nonempty ∧ Sᶜ.Nonempty ∧
      crtMinDist p C = 1 ∧
      crtSubcodeMinDist p C S = (subProdMod p S : ℝ) ∧
      ¬ (Real.logb 10 (crtSubcodeMinDist p C S / crtMinDist p C) ≤
        Real.logb 10 ((subProdMod p S : ℝ) ^ ((k : ℝ) / (n : ℝ)))) := by
  let p : Fin 2 → ℕ := ![2, 3]
  let g : Fin 2 → ℤ := ![1, 0]
  let C : ∀ j : Fin 2, Submodule (ZMod (p j)) (Fin 2 → ZMod (p j)) := fun j ↦
    Submodule.span (ZMod (p j)) {fun i ↦ (g i : ZMod (p j))}
  let S : Finset (Fin 2) := {0}
  obtain ⟨hp, hinj⟩ := fin2_prime_injective (by decide : Nat.Prime 2) (by decide : Nat.Prime 3)
    (by decide)
  have : ∀ j : Fin 2, NeZero (p j) := neZero_of_prime hp
  have hrank : ∀ j : Fin 2, Module.finrank (ZMod (p j)) (C j) = 1 :=
    fin2_span_finrank_one hp (fun _ ↦ g) (fun _ ↦ rfl)
  have hS_ne : S.Nonempty := Finset.singleton_nonempty 0
  have hSc_eq : Sᶜ = ({1} : Finset (Fin 2)) := by decide
  have hSc_ne : Sᶜ.Nonempty := by rw [hSc_eq]; exact Finset.singleton_nonempty 1
  have hpS : subProdMod p S = 2 := by rw [subProdMod_def, Finset.prod_singleton]; rfl
  have hd0 : crtMinDist p C = 1 := by
    have := nontrivial_euclideanSpace_two
    rw [crtMinDist_def]
    refine le_antisymm ?_ ?_
    · have hv_mem : intToEuclidean ![1, 0] ∈ constructionPiALattice p C := by
        rw [mem_constructionPiALattice_iff]
        refine ⟨![1, 0], fun j ↦ Submodule.subset_span (Set.mem_singleton _), rfl⟩
      have hv_ne : intToEuclidean ![1, 0] ≠ 0 := by
        rw [Ne, intToEuclidean_eq_zero]; exact fun h ↦ by simpa using congrFun h 0
      have hnorm : ‖intToEuclidean ![1, 0]‖ = 1 := by
        have hsq : ‖intToEuclidean ![1, 0]‖ ^ 2 = 1 := by
          rw [norm_intToEuclidean_fin2_sq]; norm_num
        nlinarith [norm_nonneg (intToEuclidean ![1, 0])]
      exact (ZLattice.minNorm_le_norm hv_mem hv_ne).trans_eq hnorm
    · have hle : constructionPiALattice p C ≤ stdEuclideanLattice 2 := by
        rw [constructionPiALattice_def]; exact constructionALattice_le_stdEuclideanLattice _
      obtain ⟨v, hv_mem, hv_ne, hv_norm⟩ :=
        ZLattice.exists_mem_ne_zero_norm_eq_minNorm (constructionPiALattice p C)
      rw [← minNorm_stdEuclideanLattice (by norm_num : 0 < 2), ← hv_norm]
      exact ZLattice.minNorm_le_norm (hle hv_mem) hv_ne
  have hdS : crtSubcodeMinDist p C S = (subProdMod p S : ℝ) := by
    have := nontrivial_euclideanSpace_two
    rw [crtSubcodeMinDist_def, hpS]
    refine le_antisymm ?_ ?_
    · have hv_mem : intToEuclidean ![2, 0] ∈ crtSubcodeLattice p C S := by
        rw [crtSubcodeLattice_def, intToEuclidean_mem_constructionALattice_iff,
          mem_crtSubcodeZero_iff]
        refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · have hj0 : j = 0 := Finset.mem_singleton.mp hj
          subst hj0; rw [crtProj_intCast]; ext i; fin_cases i <;> decide
        · have hj1 : j = 1 := Finset.mem_singleton.mp (hSc_eq ▸ Finset.mem_compl.mpr hj)
          subst hj1; rw [crtProj_intCast]
          rw [Submodule.mem_span_singleton]
          refine ⟨2, ?_⟩; ext i; fin_cases i <;> simp [g]
      have hv_ne : intToEuclidean ![2, 0] ≠ 0 := by
        rw [Ne, intToEuclidean_eq_zero]; exact fun h ↦ by simpa using congrFun h 0
      have hnorm : ‖intToEuclidean ![2, 0]‖ = 2 := by
        have hsq : ‖intToEuclidean ![2, 0]‖ ^ 2 = 4 := by
          rw [norm_intToEuclidean_fin2_sq]; norm_num
        nlinarith [norm_nonneg (intToEuclidean ![2, 0])]
      exact (ZLattice.minNorm_le_norm hv_mem hv_ne).trans_eq (by simpa using hnorm)
    · obtain ⟨v, hv_mem, hv_ne, hv_norm⟩ :=
        ZLattice.exists_mem_ne_zero_norm_eq_minNorm (crtSubcodeLattice p C S)
      rw [← hv_norm]
      rw [crtSubcodeLattice_def, mem_constructionALattice_iff] at hv_mem
      obtain ⟨z, hz, rfl⟩ := hv_mem
      have hz_ne : z ≠ 0 := fun h ↦ hv_ne (by simp [h])
      have hz0 : crtProj p 2 (fun i ↦ (z i : ZMod (prodMod p))) 0 = 0 :=
        (mem_crtSubcodeZero_iff.mp hz).1 0 (Finset.mem_singleton_self 0)
      rw [crtProj_intCast] at hz0
      have hdvd0 : (2 : ℤ) ∣ z 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (z 0) 2).mp (congrFun hz0 0)
      have hdvd1 : (2 : ℤ) ∣ z 1 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (z 1) 2).mp (congrFun hz0 1)
      have hsq_ge4 : (4 : ℤ) ≤ (z 0) ^ 2 + (z 1) ^ 2 := by
        rcases fin2_ne_zero_iff.mp hz_ne with h0 | h1
        · have := sq_ge_of_dvd_ne_zero h0 hdvd0
          nlinarith [sq_nonneg (z 1)]
        · have := sq_ge_of_dvd_ne_zero h1 hdvd1
          nlinarith [sq_nonneg (z 0)]
      have hnorm_sq : (4 : ℝ) ≤ ‖intToEuclidean z‖ ^ 2 := by
        rw [norm_intToEuclidean_fin2_sq]; exact_mod_cast hsq_ge4
      norm_num; nlinarith [norm_nonneg (intToEuclidean z)]
  have hnot_le : ¬ (Real.logb 10 (crtSubcodeMinDist p C S / crtMinDist p C) ≤
      Real.logb 10 ((subProdMod p S : ℝ) ^ (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)))) := by
    rw [hdS, hd0, div_one, hpS]
    push_cast
    rw [Real.logb_rpow_eq_mul_logb_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_pos : 0 < Real.logb 10 2 := Real.logb_pos (by norm_num) one_lt_two
    linarith
  exact ⟨2, 2, 1, p, C, S, hp, hinj, by norm_num, by norm_num, hrank, hS_ne, hSc_ne,
    hd0, hdS, hnot_le⟩

end Papers.arxiv_2501_14921

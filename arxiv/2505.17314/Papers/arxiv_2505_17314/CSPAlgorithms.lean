module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2505_17314.CSPAlgBrute
public import Papers.arxiv_2505_17314.CSPAlgLinear
public import Papers.arxiv_2505_17314.CSPAlgQuad
public import Papers.arxiv_2505_17314.CSPHardness
public import Papers.arxiv_2505_17314.CSPNonReducible

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 4.3, Theorem 1.2, Unconditional Word-RAM Lower Bounds, and Section 4.2 LVWW Reduction

Completes the algorithmic and classification results of `arXiv:2505.17314` under standard Lean
axioms:

1. **Unconditional Word-RAM lower bounds (`article.tex:174, 183, 480`)**:
   - `not_maxCSPSetAtRate_sort4_lt_four`: `maxCSP_3([Sort_4])` on `Nodup` set instances requires
     `Ω(n^4)` Word-RAM instructions (whereas `familyDegree = 2` and `quadOmega 3 ≤ 3 < 4`), showing
     that the `O(n^{ω(⌊k/3⌋, ⌈k/3⌉, ⌈(k-1)/3⌉) + ε})` bound of Theorem 4.3(2) requires
     `familyMaxArity F ≤ 2` (or `O(m + ...)`).
   - `not_maxCSPSetAtRate_nor2_lt_two`: `maxCSP_1([NOR_2])` on `Nodup` set instances requires
     `Ω(n^2)` Word-RAM instructions (whereas `familyMaxArity = 2`, `familyDegree = 2`, and
     `rectMatMulOmega 0 1 0 = 1 < 2`), showing that `k ≥ 3` (with `k = 2` handled in `O(n^2)`) is
     sharp for Theorem 4.3(2).
2. **Section 4.2 LVWW weighted `h`-uniform `ℓ`-partite hyperclique reduction
   (`article.tex:905–932`)**:
   - `lvww_hyperclique_bijection_and_weight_eq`: exact bijection between ordered `ℓ`-cliques on
     `powersetCard (k / ℓ) (Fin n)` and weight-`k` subsets preserving the exact CSP objective via
     lexicographically-first monomial ownership.
3. **Combined Theorem 4.3 (`csp_algorithms`), Theorem 1.2 (`main_csp_classification`), and
   non-degenerate witnesses**.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

/-! ### 1. Unconditional Word-RAM Lower Bounds on Duplicate-Free Set Instances -/

private lemma encodeCSPInstance_singlePred_getElem_eq {r n : ℕ}
    (φ : (Fin r → Bool) → Bool)
    (cs₁ cs₂ : List (CSPConstraint [ConstraintPred.mk r φ] n))
    (j : ℕ) (hlen : cs₁.length = cs₂.length)
    (hother : ∀ i (hi1 : i < cs₁.length) (hi2 : i < cs₂.length), i ≠ j → cs₁[i] = cs₂[i]) :
    let F := [ConstraintPred.mk r φ]
    let e₁ := encodeCSPInstance (CSPInstance.mk n cs₁ : CSPInstance F)
    let e₂ := encodeCSPInstance (CSPInstance.mk n cs₂ : CSPInstance F)
    e₁.length = 2 + (r + 1) * cs₁.length ∧
    e₁.length = e₂.length ∧
    ∀ idx < e₁.length, (idx < 2 + (r + 1) * j ∨ 2 + (r + 1) * (j + 1) ≤ idx) →
      e₁.getD idx 0 = e₂.getD idx 0 := by
  intro F e₁ e₂
  let encC (c : CSPConstraint F n) : List ℕ :=
    c.predIdx.val :: List.ofFn (fun t : Fin (F[c.predIdx]).arity ↦ (c.vars t).val)
  have henc_len : ∀ c : CSPConstraint F n, (encC c).length = r + 1 := fun c ↦ by
    rcases c with ⟨⟨val, isLt⟩, vars⟩
    have hv : val = 0 := by simp [F] at isLt; omega
    subst hv
    simp [encC, F]
  have hfl_len : ∀ cs : List (CSPConstraint F n), (cs.flatMap encC).length = (r + 1) * cs.length :=
    fun cs ↦ by
      rw [List.length_flatMap]; simp [henc_len, Nat.mul_comm]
  have hlen1 : e₁.length = 2 + (r + 1) * cs₁.length := by
    dsimp only [e₁]; rw [encodeCSPInstance_eq]
    rw [List.length_append, List.length_cons, List.length_cons, List.length_nil]
    change 2 + (cs₁.flatMap encC).length = _; rw [hfl_len]
  have hlen2 : e₂.length = 2 + (r + 1) * cs₂.length := by
    dsimp only [e₂]; rw [encodeCSPInstance_eq]
    rw [List.length_append, List.length_cons, List.length_cons, List.length_nil]
    change 2 + (cs₂.flatMap encC).length = _; rw [hfl_len]
  have hlen_e : e₁.length = e₂.length := by rw [hlen1, hlen2, hlen]
  refine ⟨hlen1, hlen_e, fun idx _ ha ↦ ?_⟩
  simp only [List.getD_eq_getElem?_getD]
  by_cases h0 : idx = 0
  · subst h0; rfl
  · by_cases h1 : idx = 1
    · subst h1; simp [e₁, e₂, encodeCSPInstance_eq, hlen]
    · refine congrArg (fun o : Option ℕ ↦ o.getD 0) ?_
      have hidx_eq : ∀ cs : List (CSPConstraint F n),
          (n :: cs.length :: cs.flatMap encC)[idx]? = (cs.flatMap encC)[idx - 2]? := fun cs ↦ by
        rcases idx with _ | _ | k
        · omega
        · omega
        · rfl
      change (n :: cs₁.length :: cs₁.flatMap encC)[idx]? =
        (n :: cs₂.length :: cs₂.flatMap encC)[idx]?
      rw [hidx_eq cs₁, hidx_eq cs₂]
      by_cases hlt : idx - 2 < (r + 1) * cs₁.length
      · have hget_flat : ∀ (cs : List (CSPConstraint F n)) (t : ℕ) (ht : t < (r + 1) * cs.length),
            (cs.flatMap encC)[t]? =
              (encC (cs[t / (r + 1)]'(Nat.div_lt_of_lt_mul ht)))[t % (r + 1)]? := by
          intro cs t ht
          let q := t / (r + 1); let rem := t % (r + 1)
          have hq_lt : q < cs.length := Nat.div_lt_of_lt_mul ht
          have hrem_lt : rem < r + 1 := Nat.mod_lt t (Nat.succ_pos r)
          have hsplit : cs = cs.take q ++ cs[q]'hq_lt :: cs.drop (q + 1) := by
            conv_lhs => rw [← List.take_append_drop q cs]
            rw [List.drop_eq_getElem_cons hq_lt]
          have htake_len : ((cs.take q).flatMap encC).length = (r + 1) * q := by
            rw [hfl_len, List.length_take, Nat.min_eq_left hq_lt.le]
          conv_lhs => rw [hsplit]
          have hsub_eq : t - (r + 1) * q = rem :=
            Nat.sub_eq_of_eq_add' (Nat.div_add_mod t (r + 1)).symm
          have hle_t : (r + 1) * q ≤ t := by
            have := Nat.div_add_mod t (r + 1); dsimp only [q] at this ⊢; omega
          rw [List.flatMap_append, List.flatMap_cons,
            List.getElem?_append_right (by rw [htake_len]; exact hle_t), htake_len, hsub_eq,
            List.getElem?_append_left (by rw [henc_len]; exact hrem_lt)]
        have hlt2 : idx - 2 < (r + 1) * cs₂.length := hlen ▸ hlt
        rw [hget_flat cs₁ (idx - 2) hlt, hget_flat cs₂ (idx - 2) hlt2]
        have hq_ne : (idx - 2) / (r + 1) ≠ j := by
          intro hEq
          have hdm := Nat.div_add_mod (idx - 2) (r + 1)
          have hrm := Nat.mod_lt (idx - 2) (by omega : 0 < r + 1)
          rw [hEq] at hdm
          have hmul_add : (r + 1) * (j + 1) = (r + 1) * j + (r + 1) := by ring
          rcases ha with hlo | hhi
          · omega
          · rw [hmul_add] at hhi; omega
        rw [hother _ (Nat.div_lt_of_lt_mul hlt) (Nat.div_lt_of_lt_mul hlt2) hq_ne]
      · rw [List.getElem?_eq_none (by rw [hfl_len]; exact Nat.le_of_not_lt hlt),
          List.getElem?_eq_none (by rw [hfl_len, ← hlen]; exact Nat.le_of_not_lt hlt)]

/-- Unconditional `Ω(n^4)` Word-RAM lower bound for `maxCSP_3([Sort_4])` on duplicate-free
constraint sets (`article.tex:174, 183, 480`): even though `familyDegree [Sort_4] = 2` and
`quadOmega 3 = ω ≤ 3 < 4`, reading the `Ω(n^4)` distinct 4-ary constraints requires `Ω(n^4)`
instructions. -/
theorem not_maxCSPSetAtRate_sort4_lt_four :
    familyDegree [ConstraintPred.mk 4 sort4] = 2 ∧
    quadOmega 3 ≤ 3 ∧
    ∀ γ : ℝ, γ < 4 → ¬ MaxCSPSetAtRate [ConstraintPred.mk 4 sort4] 3 γ := by
  have hdeg : familyDegree [ConstraintPred.mk 4 sort4] = 2 := by
    simp [section1_degree_two_examples.2.2.1]
  have hom : quadOmega 3 ≤ 3 := (quadOmega_bounds (by decide : 3 ≤ 3)).2.2.2.2
  refine ⟨hdeg, hom, fun γ hγ hsolv ↦ ?_⟩
  let F : ConstraintFamily := [ConstraintPred.mk 4 sort4]
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := hsolv
  let γ₁ : ℝ := max γ 0
  have hγ₁_lt : γ₁ < 4 := max_lt hγ (by norm_num)
  set δ : ℝ := 4 - γ₁
  have hδ : 0 < δ := sub_pos.mpr hγ₁_lt
  let n : ℕ := max 20 (⌈(16 * (K : ℝ) + 2) ^ (1 / δ)⌉₊ + 1)
  have hn20 : 20 ≤ n := le_max_left _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hK_lt_m : (K : ℝ) * (n : ℝ) ^ γ < (((n - 3) * (n - 4) * (n - 5) * (n - 6) : ℕ) : ℝ) := by
    have hgt : (16 * (K : ℝ) + 2) ^ (1 / δ) < (n : ℝ) := by
      have h1 : ⌈(16 * (K : ℝ) + 2) ^ (1 / δ)⌉₊ + 1 ≤ n := le_max_right _ _
      calc (16 * (K : ℝ) + 2) ^ (1 / δ) ≤ (⌈(16 * (K : ℝ) + 2) ^ (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
        _ < (⌈(16 * (K : ℝ) + 2) ^ (1 / δ)⌉₊ : ℝ) + 1 := lt_add_one _
        _ ≤ (n : ℝ) := by exact_mod_cast h1
    have hpow_gt : 16 * (K : ℝ) + 2 < (n : ℝ) ^ δ := by
      have := Real.rpow_lt_rpow (by positivity) hgt hδ
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at this
    have h16_n4 : n ^ 4 ≤ 16 * ((n - 3) * (n - 4) * (n - 5) * (n - 6)) := by
      have h1 : n ≤ 2 * (n - 6) := by omega
      calc n ^ 4 ≤ (2 * (n - 6)) ^ 4 := Nat.pow_le_pow_left h1 4
        _ = 16 * ((n - 6) * (n - 6) * (n - 6) * (n - 6)) := by ring
        _ ≤ 16 * ((n - 3) * (n - 4) * (n - 5) * (n - 6)) :=
            Nat.mul_le_mul_left 16 (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) le_rfl)
    have hγ_le_γ₁ : (n : ℝ) ^ γ ≤ (n : ℝ) ^ γ₁ :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (le_max_left γ 0)
    have hn4_eq : ((n ^ 4 : ℕ) : ℝ) = (n : ℝ) ^ γ₁ * (n : ℝ) ^ δ := by
      rw [← Real.rpow_add hn_pos, show γ₁ + δ = (4 : ℕ) by dsimp [δ]; norm_num, Real.rpow_natCast]
      norm_cast
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
    have hγ₁_pos : (0 : ℝ) < (n : ℝ) ^ γ₁ := Real.rpow_pos_of_pos hn_pos γ₁
    have h16_r : ((n ^ 4 : ℕ) : ℝ) ≤
        16 * (((n - 3) * (n - 4) * (n - 5) * (n - 6) : ℕ) : ℝ) := by exact_mod_cast h16_n4
    nlinarith
  let U : Finset (Fin n) := Finset.univ.filter fun u ↦ 3 ≤ u.val
  have hU_card : U.card = n - 3 := by
    have hcomp : (Finset.univ.filter fun u : Fin n ↦ u.val < 3).card = 3 := by
      have : (Finset.univ.filter fun u : Fin n ↦ u.val < 3) =
          {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
        ext ⟨v, hv⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [this, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_pair (by simp [Fin.ext_iff])]
    have hdisj : Disjoint U (Finset.univ.filter fun u : Fin n ↦ u.val < 3) :=
      Finset.disjoint_left.mpr fun u h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : U ∪ (Finset.univ.filter fun u : Fin n ↦ u.val < 3) = Finset.univ := by
      ext u; by_cases h : u.val < 3 <;> simp [U, h]; omega
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcomp] at hsum; omega
  let T4 : Finset (Fin n × Fin n × Fin n × Fin n) :=
    (U ×ˢ U ×ˢ U ×ˢ U).filter fun t ↦
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2
  have hT4_card : T4.card = (n - 3) * (n - 4) * (n - 5) * (n - 6) := by
    have hbij : T4.card =
        (U.sigma fun a ↦ (U.erase a).sigma fun b ↦
          ((U.erase a).erase b).sigma fun c ↦ ((U.erase a).erase b).erase c).card := by
      refine Finset.card_bij (fun t _ ↦ ⟨t.1, ⟨t.2.1, ⟨t.2.2.1, t.2.2.2⟩⟩⟩) ?_ ?_ ?_
      · intro ⟨a, b, c, d⟩ ht
        obtain ⟨hmem, h12, h13, h14, h23, h24, h34⟩ := Finset.mem_filter.mp ht
        obtain ⟨ha, hb, hc, hd⟩ := by simpa only [Finset.mem_product] using hmem
        simp [Finset.mem_sigma, Finset.mem_erase, ha, hb, hc, hd,
          h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
      · intro ⟨a₁, b₁, c₁, d₁⟩ _ ⟨a₂, b₂, c₂, d₂⟩ _ hEq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
        rcases hEq with ⟨rfl, rfl, rfl, rfl⟩; rfl
      · rintro ⟨a, b, c, d⟩ hs
        simp only [Finset.mem_sigma, Finset.mem_erase] at hs
        rcases hs with ⟨ha, ⟨hba, hb⟩, ⟨hcb, hca, hc⟩, ⟨hdc, hdb, hda, hd⟩⟩
        exact ⟨(a, b, c, d), Finset.mem_filter.mpr
          ⟨by simp [Finset.mem_product, ha, hb, hc, hd],
           hba.symm, hca.symm, hda.symm, hcb.symm, hdb.symm, hdc.symm⟩, rfl⟩
    rw [hbij, Finset.card_sigma]; simp_rw [Finset.card_sigma]
    have hstep : ∀ a ∈ U, ∀ b ∈ U.erase a, ∀ c ∈ (U.erase a).erase b,
        (((U.erase a).erase b).erase c).card = n - 6 := fun a ha b hb c hc ↦ by
      rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha,
        hU_card]; omega
    have hstep2 : ∀ a ∈ U, ∀ b ∈ U.erase a,
        ∑ c ∈ (U.erase a).erase b, (((U.erase a).erase b).erase c).card = (n - 5) * (n - 6) :=
      fun a ha b hb ↦ by
        rw [Finset.sum_congr rfl fun c hc ↦ hstep a ha b hb c hc, Finset.sum_const,
          Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, hU_card, smul_eq_mul,
          show n - 3 - 1 - 1 = n - 5 from by omega]
    have hstep3 : ∀ a ∈ U,
        ∑ b ∈ U.erase a, ∑ c ∈ (U.erase a).erase b, (((U.erase a).erase b).erase c).card =
          (n - 4) * ((n - 5) * (n - 6)) := fun a ha ↦ by
      rw [Finset.sum_congr rfl fun b hb ↦ hstep2 a ha b hb, Finset.sum_const,
        Finset.card_erase_of_mem ha, hU_card, smul_eq_mul, show n - 3 - 1 = n - 4 from by omega]
    rw [Finset.sum_congr rfl hstep3, Finset.sum_const, hU_card, smul_eq_mul]; ring
  let mkC (t : Fin n × Fin n × Fin n × Fin n) : CSPConstraint F n :=
    { predIdx := ⟨0, by decide⟩, vars := ![t.1, t.2.1, t.2.2.1, t.2.2.2] }
  have hmkC_inj : Function.Injective mkC := fun ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h ↦ by
    have hsig := congrArg (fun c : CSPConstraint F n ↦ (⟨c.predIdx, c.vars⟩ :
      Σ idx : Fin F.length, Fin (F[idx]).arity → Fin n)) h
    have hv : (![a₁, b₁, c₁, d₁] : Fin 4 → Fin n) = ![a₂, b₂, c₂, d₂] :=
      eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
    exact Prod.ext (congrFun hv 0) (Prod.ext (congrFun hv 1) (Prod.ext (congrFun hv 2)
      (congrFun hv 3)))
  let L4 : List (Fin n × Fin n × Fin n × Fin n) := T4.toList
  have hL4_nd : L4.Nodup := Finset.nodup_toList T4
  have hL4_len : L4.length = (n - 3) * (n - 4) * (n - 5) * (n - 6) := by
    rw [Finset.length_toList, hT4_card]
  let cs0 : List (CSPConstraint F n) := L4.map mkC
  let Φ0 : CSPInstance F := ⟨n, cs0⟩
  let x0 : CSPSetInstance F := ⟨Φ0, hL4_nd.map hmkC_inj⟩
  have hm0 : Φ0.constraints.length = (n - 3) * (n - 4) * (n - 5) * (n - 6) := by
    simp [Φ0, cs0, hL4_len]
  let aStar : Fin n → Bool := fun u ↦ decide (u.val < 3)
  have haStar_wt : IsWeightK 3 aStar := by
    change (Finset.univ.filter fun u : Fin n ↦ decide (u.val < 3) = true).card = 3
    have : (Finset.univ.filter fun u : Fin n ↦ decide (u.val < 3) = true) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
      ext ⟨v, hv⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [this, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_pair (by simp [Fin.ext_iff])]
  have heval0_star : Φ0.eval aStar = cs0.length := by
    dsimp only [Φ0]; rw [CSPInstance.eval_eq_length_filter]
    rw [List.filter_eq_self.mpr]
    intro c hc
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have htT : t ∈ T4 := Finset.mem_toList.mp ht
    obtain ⟨hmem, _⟩ := Finset.mem_filter.mp htT
    obtain ⟨ha, hb, hc', hd⟩ := by simpa only [Finset.mem_product] using hmem
    have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hb).2
    have h3 := (Finset.mem_filter.mp hc').2; have h4 := (Finset.mem_filter.mp hd).2
    have e1 : aStar t.1 = false := by simp [aStar]; omega
    have e2 : aStar t.2.1 = false := by simp [aStar]; omega
    have e3 : aStar t.2.2.1 = false := by simp [aStar]; omega
    have e4 : aStar t.2.2.2 = false := by simp [aStar]; omega
    change sort4 (aStar ∘ ![t.1, t.2.1, t.2.2.1, t.2.2.2]) = true
    simp [sort4_eq, Function.comp_apply, e1, e2, e3, e4]
  have hmax0 : maxCSPVal 3 Φ0 = cs0.length :=
    le_antisymm (Finset.sup_le fun a _ ↦ List.length_filter_le _ _)
      (heval0_star ▸ (minCSPVal_le_eval_and_eval_le_maxCSPVal Φ0 haStar_wt).2)
  have heval0_other : ∀ a : Fin n → Bool, IsWeightK 3 a → a ≠ aStar →
      Φ0.eval a + 2 ≤ cs0.length := by
    classical
    intro a hwt hne
    have hex_u : ∃ u ∈ U, a u = true := by
      by_contra hno; push Not at hno
      apply hne; funext v
      by_cases hv3 : v.val < 3
      · have hsub : (Finset.univ.filter fun u : Fin n ↦ a u = true) ⊆
            (Finset.univ.filter fun u : Fin n ↦ u.val < 3) := by
          intro u hu
          have hau := (Finset.mem_filter.mp hu).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hge; exact hno u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) hau
        have hcard3 : (Finset.univ.filter fun u : Fin n ↦ u.val < 3).card = 3 := by
          have : (Finset.univ.filter fun u : Fin n ↦ u.val < 3) =
              {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
            ext ⟨x, hx⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff]; omega
          rw [this, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
            Finset.card_pair (by simp [Fin.ext_iff])]
        have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard3]; exact hwt.symm.le)
        have hv_in : v ∈ Finset.univ.filter fun u : Fin n ↦ a u = true := by
          rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv3⟩
        simp [aStar, hv3, (Finset.mem_filter.mp hv_in).2]
      · have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hfa : a v = false := Bool.eq_false_iff.mpr (hno v hvU)
        simp [aStar, hv3, hfa]
    obtain ⟨u, huU, hau⟩ := hex_u
    let Z0 : Finset (Fin n) := U.filter fun v ↦ a v = false
    have hZ0_card : 4 ≤ Z0.card := by
      have hsub : U ⊆ Z0 ∪ (Finset.univ.filter fun v : Fin n ↦ a v = true) := fun v hv ↦ by
        cases h : a v
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      change _ ≤ Z0.card + (Finset.univ.filter fun v : Fin n ↦ a v = true).card at hle
      have h3 : (Finset.univ.filter fun v : Fin n ↦ a v = true).card = 3 := hwt
      omega
    obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < Z0.card)
    obtain ⟨x2, hx2_er⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hx1]; omega : 0 < (Z0.erase x1).card)
    obtain ⟨x3, hx3_er⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hx2_er, Finset.card_erase_of_mem hx1]; omega :
        0 < ((Z0.erase x1).erase x2).card)
    obtain ⟨x4, hx4_er⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hx3_er, Finset.card_erase_of_mem hx2_er,
            Finset.card_erase_of_mem hx1]; omega :
        0 < (((Z0.erase x1).erase x2).erase x3).card)
    have hx2 := Finset.mem_of_mem_erase hx2_er
    have hx3 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx3_er)
    have hx4 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx4_er))
    have h12 : x1 ≠ x2 := (Finset.ne_of_mem_erase hx2_er).symm
    have h13 : x1 ≠ x3 := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx3_er)).symm
    have h23 : x2 ≠ x3 := (Finset.ne_of_mem_erase hx3_er).symm
    have h14 : x1 ≠ x4 :=
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx4_er))).symm
    have h24 : x2 ≠ x4 := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx4_er)).symm
    have h34 : x3 ≠ x4 := (Finset.ne_of_mem_erase hx4_er).symm
    have hux : ∀ x ∈ Z0, x ≠ u := fun x hx e ↦ by
      subst e; have := (Finset.mem_filter.mp hx).2; rw [hau] at this; cases this
    let tA : Fin n × Fin n × Fin n × Fin n := (x1, u, x2, x3)
    let tB : Fin n × Fin n × Fin n × Fin n := (x1, u, x2, x4)
    have htA : tA ∈ T4 := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hx1).1, Finset.mem_product.mpr
        ⟨huU, Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hx2).1,
          (Finset.mem_filter.mp hx3).1⟩⟩⟩,
       hux x1 hx1, h12, h13, (hux x2 hx2).symm, (hux x3 hx3).symm, h23⟩
    have htB : tB ∈ T4 := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hx1).1, Finset.mem_product.mpr
        ⟨huU, Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hx2).1,
          (Finset.mem_filter.mp hx4).1⟩⟩⟩,
       hux x1 hx1, h12, h14, (hux x2 hx2).symm, (hux x4 hx4).symm, h24⟩
    have hAB_ne : mkC tA ≠ mkC tB := fun e ↦ h34 (congrArg (fun q ↦ q.2.2.2) (hmkC_inj e))
    have hcA_false : (F[(mkC tA).predIdx]).pred (a ∘ (mkC tA).vars) = false := by
      change sort4 (a ∘ ![x1, u, x2, x3]) = false
      simp [sort4_eq, Function.comp_apply, (Finset.mem_filter.mp hx1).2, hau,
        (Finset.mem_filter.mp hx2).2, (Finset.mem_filter.mp hx3).2]
    have hcB_false : (F[(mkC tB).predIdx]).pred (a ∘ (mkC tB).vars) = false := by
      change sort4 (a ∘ ![x1, u, x2, x4]) = false
      simp [sort4_eq, Function.comp_apply, (Finset.mem_filter.mp hx1).2, hau,
        (Finset.mem_filter.mp hx2).2, (Finset.mem_filter.mp hx4).2]
    have hsub_sat : (cs0.filter fun c ↦ (F[c.predIdx]).pred (a ∘ c.vars)).toFinset ⊆
        (cs0.toFinset.erase (mkC tA)).erase (mkC tB) := by
      intro c hc
      rw [List.mem_toFinset, List.mem_filter] at hc
      refine Finset.mem_erase.mpr ⟨(fun e ↦ by subst e; rw [hcB_false] at hc; cases hc.2),
        Finset.mem_erase.mpr ⟨(fun e ↦ by subst e; rw [hcA_false] at hc; cases hc.2),
          List.mem_toFinset.mpr hc.1⟩⟩
    have hnd_cs0 : cs0.Nodup := hL4_nd.map hmkC_inj
    have hnd_filt : (cs0.filter fun c ↦ (F[c.predIdx]).pred (a ∘ c.vars)).Nodup :=
      hnd_cs0.filter _
    have hmemA : mkC tA ∈ cs0.toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨tA, Finset.mem_toList.mpr htA, rfl⟩)
    have hmemB : mkC tB ∈ cs0.toFinset.erase (mkC tA) :=
      Finset.mem_erase.mpr ⟨hAB_ne.symm,
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨tB, Finset.mem_toList.mpr htB, rfl⟩)⟩
    have hcard_le := Finset.card_le_card hsub_sat
    rw [List.toFinset_card_of_nodup hnd_filt, Finset.card_erase_of_mem hmemB,
      Finset.card_erase_of_mem hmemA, List.toFinset_card_of_nodup hnd_cs0] at hcard_le
    have hcs0_ge2 : 2 ≤ cs0.length := by
      have : 2 ≤ cs0.toFinset.card := by
        calc 2 = ({mkC tA, mkC tB} : Finset _).card := (Finset.card_pair hAB_ne).symm
          _ ≤ cs0.toFinset.card := Finset.card_le_card (by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hmemA
              · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_of_mem_erase hmemB)
      rwa [List.toFinset_card_of_nodup hnd_cs0] at this
    change (cs0.filter fun c ↦ (F[c.predIdx]).pred (a ∘ c.vars)).length + 2 ≤ cs0.length
    omega
  let w := max (logWidth kW Φ0.scale) (logWidth 3 Φ0.scale)
  have hw_kW : logWidth kW Φ0.scale ≤ w := le_max_left _ _
  have hfit0 : InputFits w (encodeCSPInstance Φ0) :=
    (inputFits_encodeCSPInstance Φ0).mono (le_max_right _ _)
  obtain ⟨steps0, hexec0, hsteps0_le⟩ := hp x0 w hw_kW hfit0
  have hsteps0_lt : steps0 < cs0.length := by
    have hbd := hb x0 w (by dsimp [x0, Φ0]; omega) hw_kW
    have hreal : (steps0 : ℝ) < (cs0.length : ℝ) :=
      calc (steps0 : ℝ) ≤ (time x0 w : ℝ) := by exact_mod_cast hsteps0_le
        _ ≤ (K : ℝ) * (n : ℝ) ^ γ := hbd
        _ < (((n - 3) * (n - 4) * (n - 5) * (n - 6) : ℕ) : ℝ) := hK_lt_m
        _ = (cs0.length : ℝ) := by rw [← hm0]
    exact_mod_cast hreal
  let blockOf (j : Fin cs0.length) : Finset ℕ :=
    Finset.Ico (2 + 5 * j.val) (2 + 5 * (j.val + 1))
  have hdisj_blk : Pairwise fun j₁ j₂ : Fin cs0.length ↦ Disjoint (blockOf j₁) (blockOf j₂) := by
    intro j₁ j₂ hne
    refine Finset.disjoint_left.mpr fun a h1 h2 ↦ ?_
    simp only [blockOf, Finset.mem_Ico] at h1 h2
    have : j₁.val ≠ j₂.val := fun e ↦ hne (Fin.ext e)
    omega
  let csJ (j : Fin cs0.length) : List (CSPConstraint F n) :=
    let t := L4[j.val]'(by simpa [cs0] using j.isLt)
    cs0.set j.val (mkC (t.1, ⟨0, by omega⟩, t.2.2.1, t.2.2.2))
  let ΦJ (j : Fin cs0.length) : CSPInstance F := ⟨n, csJ j⟩
  have hcsJ_len : ∀ j : Fin cs0.length, (csJ j).length = cs0.length := fun _ ↦ List.length_set
  have hcsJ_nd : ∀ j : Fin cs0.length, (csJ j).Nodup := fun j ↦ by
    let t := L4[j.val]'(by simpa [cs0] using j.isLt)
    let cNew := mkC (t.1, ⟨0, by omega⟩, t.2.2.1, t.2.2.2)
    have hnot_in : cNew ∉ cs0 := fun hmem ↦ by
      obtain ⟨t', ht', hEq⟩ := List.mem_map.mp hmem
      have h0_val : t'.2.1 = ⟨0, by omega⟩ := congrArg (fun q ↦ q.2.1) (hmkC_inj hEq)
      have ht'U : t'.2.1 ∈ U := by
        have := (Finset.mem_filter.mp (Finset.mem_toList.mp ht')).1
        exact (Finset.mem_product.mp (Finset.mem_product.mp this).2).1
      have hge3 := (Finset.mem_filter.mp ht'U).2
      rw [h0_val] at hge3; dsimp at hge3; omega
    have hnd0 : cs0.Nodup := hL4_nd.map hmkC_inj
    rw [List.nodup_iff_injective_getElem] at hnd0 ⊢
    intro i₁ i₂ hEq
    dsimp only at hEq
    have h1 : i₁.val < cs0.length := by rw [← hcsJ_len j]; exact i₁.isLt
    have h2 : i₂.val < cs0.length := by rw [← hcsJ_len j]; exact i₂.isLt
    by_cases hi1 : i₁.val = j.val <;> by_cases hi2 : i₂.val = j.val
    · exact Fin.ext (hi1.trans hi2.symm)
    · exfalso; apply hnot_in
      have hget1 : (csJ j)[i₁.val]'i₁.isLt = cNew := by simp [csJ, hi1, cNew, t]
      have hget2 : (csJ j)[i₂.val]'i₂.isLt = cs0[i₂.val]'h2 := by
        simp [csJ, List.getElem_set_of_ne (Ne.symm hi2)]
      rw [hget1, hget2] at hEq; rw [hEq]; exact List.getElem_mem h2
    · exfalso; apply hnot_in
      have hget1 : (csJ j)[i₁.val]'i₁.isLt = cs0[i₁.val]'h1 := by
        simp [csJ, List.getElem_set_of_ne (Ne.symm hi1)]
      have hget2 : (csJ j)[i₂.val]'i₂.isLt = cNew := by simp [csJ, hi2, cNew, t]
      rw [hget1, hget2] at hEq; rw [← hEq]; exact List.getElem_mem h1
    · have hget1 : (csJ j)[i₁.val]'i₁.isLt = cs0[i₁.val]'h1 := by
        simp [csJ, List.getElem_set_of_ne (Ne.symm hi1)]
      have hget2 : (csJ j)[i₂.val]'i₂.isLt = cs0[i₂.val]'h2 := by
        simp [csJ, List.getElem_set_of_ne (Ne.symm hi2)]
      rw [hget1, hget2] at hEq
      exact Fin.ext (congrArg (Fin.val : Fin cs0.length → ℕ)
        (hnd0 (a₁ := ⟨i₁.val, h1⟩) (a₂ := ⟨i₂.val, h2⟩) hEq))
  have hin_blk : ∀ j : Fin cs0.length, ∀ idx ∈ blockOf j, idx < (encodeCSPInstance Φ0).length := by
    intro j idx hidx
    have hlen_e := (encodeCSPInstance_singlePred_getElem_eq sort4 cs0 cs0 j.val rfl
      fun _ _ _ _ ↦ rfl).1
    simp only [blockOf, Finset.mem_Ico] at hidx
    have := j.isLt; change idx < (encodeCSPInstance (CSPInstance.mk n cs0)).length; omega
  obtain ⟨j0, hj0_eq⟩ := executes_eq_of_disjoint_blocks hexec0 (Nat.le_of_lt hsteps0_lt)
    blockOf hdisj_blk hin_blk
  let xJ : CSPSetInstance F := ⟨ΦJ j0, hcsJ_nd j0⟩
  have hscale_eq : (ΦJ j0).scale = Φ0.scale := by simp [CSPInstance.scale_eq, ΦJ, Φ0, hcsJ_len]
  have hfitJ : InputFits w (encodeCSPInstance (ΦJ j0)) :=
    (inputFits_encodeCSPInstance (ΦJ j0)).mono (hscale_eq.symm ▸ le_max_right _ _)
  obtain ⟨stepsJ, hexecJ, _⟩ := hp xJ w (show logWidth kW (ΦJ j0).scale ≤ w by
    rw [hscale_eq]; exact hw_kW) hfitJ
  have henc_rel := encodeCSPInstance_singlePred_getElem_eq sort4 cs0 (csJ j0) j0.val
    (hcsJ_len j0).symm (fun i hi1 hi2 hne ↦ by simp [csJ, List.getElem_set_of_ne hne.symm])
  have hval_eq : maxCSPVal 3 (ΦJ j0) = maxCSPVal 3 Φ0 := by
    obtain ⟨t1, m1, hr1, hh1, _⟩ := hexecJ
    obtain ⟨t2, m2, hr2, hh2, _⟩ := hj0_eq (encodeCSPInstance (ΦJ j0)) henc_rel.2.1.symm
      fun idx hidx ha ↦ (henc_rel.2.2 idx hidx (by
        simp only [blockOf, Finset.mem_Ico, not_and, not_lt] at ha; omega)).symm
    exact (runs_halt_unique hr1 hh1 hr2 hh2).2.1
  have hmaxJ_lt : maxCSPVal 3 (ΦJ j0) < cs0.length := by
    rw [maxCSPVal_eq_sup]
    refine (Finset.sup_lt_iff (by omega : 0 < cs0.length)).mpr fun a ha ↦ ?_
    have hwt := mem_weightKAssignments.mp ha
    by_cases hEq : a = aStar
    · subst hEq
      let t := L4[j0.val]'(by simpa [cs0] using j0.isLt)
      have htT : t ∈ T4 := Finset.mem_toList.mp (List.getElem_mem _)
      obtain ⟨hmem, _⟩ := Finset.mem_filter.mp htT
      obtain ⟨ha1, _, hc1, hd1⟩ := by simpa only [Finset.mem_product] using hmem
      have hfa1 : aStar t.1 = false := by simp [aStar]; have := (Finset.mem_filter.mp ha1).2; omega
      have hfc1 : aStar t.2.2.1 = false := by
        simp [aStar]; have := (Finset.mem_filter.mp hc1).2; omega
      have hfd1 : aStar t.2.2.2 = false := by
        simp [aStar]; have := (Finset.mem_filter.mp hd1).2; omega
      have hf0 : aStar ⟨0, by omega⟩ = true := by simp [aStar]
      let cNew := mkC (t.1, ⟨0, by omega⟩, t.2.2.1, t.2.2.2)
      have hcNew_false : (F[cNew.predIdx]).pred (aStar ∘ cNew.vars) = false := by
        change sort4 (aStar ∘ ![t.1, ⟨0, by omega⟩, t.2.2.1, t.2.2.2]) = false
        simp [sort4_eq, Function.comp_apply, hfa1, hf0, hfc1, hfd1]
      have hcNew_mem : cNew ∈ csJ j0 := by
        have hltJ : j0.val < (csJ j0).length := by rw [hcsJ_len]; exact j0.isLt
        have hget : (csJ j0)[j0.val]'hltJ = cNew := by simp [csJ, cNew, t]
        rw [← hget]; exact List.getElem_mem hltJ
      have hne_self : ((csJ j0).filter fun c ↦ (F[c.predIdx]).pred (aStar ∘ c.vars)).length <
          (csJ j0).length :=
        List.length_filter_lt_length_iff_exists.mpr
          ⟨cNew, hcNew_mem, Bool.eq_false_iff.mp hcNew_false⟩
      rw [hcsJ_len] at hne_self; exact hne_self
    · have h0_le := heval0_other a hwt hEq
      have hdiff : (ΦJ j0).eval a ≤ Φ0.eval a + 1 := by
        let P (c : CSPConstraint F n) : Bool := (F[c.predIdx]).pred (a ∘ c.vars)
        have hcnt : ∀ (l : List (CSPConstraint F n)) (idx : ℕ) (v : CSPConstraint F n),
            (l.set idx v).countP P ≤ l.countP P + 1 := by
          intro l idx v
          induction l generalizing idx with
          | nil => simp
          | cons hd tl ih =>
            cases idx with
            | zero => simp [List.countP_cons]; cases P v <;> cases P hd <;> simp; omega
            | succ idx' => simp only [List.set_cons_succ, List.countP_cons]; have := ih idx'; omega
        simpa [CSPInstance.eval_eq_length_filter, ΦJ, Φ0, csJ, P,
          List.countP_eq_length_filter] using hcnt cs0 j0.val _
      omega
  rw [hmax0] at hval_eq
  omega

/-- Unconditional `Ω(n^2)` Word-RAM lower bound for `maxCSP_1([NOR_2])` on duplicate-free
constraint sets (`article.tex:174, 480`): even though `familyDegree [NOR_2] = 2`,
`familyMaxArity [NOR_2] = 2`, and `quadOmega 1 = rectMatMulOmega 0 1 0 = 1 < 2`, reading the
`Ω(n^2)` distinct binary constraints requires `Ω(n^2)` instructions. -/
theorem not_maxCSPSetAtRate_nor2_lt_two :
    familyDegree [ConstraintPred.mk 2 nor2] = 2 ∧
    familyMaxArity [ConstraintPred.mk 2 nor2] = 2 ∧
    quadOmega 1 ≤ 1 ∧
    ∀ γ : ℝ, γ < 2 → ¬ MaxCSPSetAtRate [ConstraintPred.mk 2 nor2] 1 γ := by
  have hdeg : familyDegree [ConstraintPred.mk 2 nor2] = 2 := by
    have hnor : charDeg nor2 = 2 := by rw [charDeg_eq_sup]; decide
    simp [hnor]
  have har : familyMaxArity [ConstraintPred.mk 2 nor2] = 2 := rfl
  have hom1 : quadOmega 1 ≤ 1 := by
    have h := rectMatMulOmega_le_sum 0 1 0
    simpa [quadOmega_eq] using h
  refine ⟨hdeg, har, hom1, fun γ hγ hsolv ↦ ?_⟩
  let F : ConstraintFamily := [ConstraintPred.mk 2 nor2]
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := hsolv
  let γ₁ : ℝ := max γ 0
  have hγ₁_lt : γ₁ < 2 := max_lt hγ (by norm_num)
  set δ : ℝ := 2 - γ₁
  have hδ : 0 < δ := sub_pos.mpr hγ₁_lt
  let n : ℕ := max 10 (⌈(4 * (K : ℝ) + 2) ^ (1 / δ)⌉₊ + 1)
  have hn10 : 10 ≤ n := le_max_left _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hK_lt_m : (K : ℝ) * (n : ℝ) ^ γ < (((n - 1) * (n - 2) : ℕ) : ℝ) := by
    have hgt : (4 * (K : ℝ) + 2) ^ (1 / δ) < (n : ℝ) := by
      have h1 : ⌈(4 * (K : ℝ) + 2) ^ (1 / δ)⌉₊ + 1 ≤ n := le_max_right _ _
      calc (4 * (K : ℝ) + 2) ^ (1 / δ) ≤ (⌈(4 * (K : ℝ) + 2) ^ (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
        _ < (⌈(4 * (K : ℝ) + 2) ^ (1 / δ)⌉₊ : ℝ) + 1 := lt_add_one _
        _ ≤ (n : ℝ) := by exact_mod_cast h1
    have hpow_gt : 4 * (K : ℝ) + 2 < (n : ℝ) ^ δ := by
      have := Real.rpow_lt_rpow (by positivity) hgt hδ
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at this
    have h4_n2 : n ^ 2 ≤ 4 * ((n - 1) * (n - 2)) := by
      have h1 : n ≤ 2 * (n - 2) := by omega
      calc n ^ 2 ≤ (2 * (n - 2)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 4 * ((n - 2) * (n - 2)) := by ring
        _ ≤ 4 * ((n - 1) * (n - 2)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (by omega))
    have hγ_le_γ₁ : (n : ℝ) ^ γ ≤ (n : ℝ) ^ γ₁ :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (le_max_left γ 0)
    have hn2_eq : ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ γ₁ * (n : ℝ) ^ δ := by
      rw [← Real.rpow_add hn_pos, show γ₁ + δ = (2 : ℕ) by dsimp [δ]; norm_num, Real.rpow_natCast]
      norm_cast
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
    have hγ₁_pos : (0 : ℝ) < (n : ℝ) ^ γ₁ := Real.rpow_pos_of_pos hn_pos γ₁
    have h4_r : ((n ^ 2 : ℕ) : ℝ) ≤ 4 * (((n - 1) * (n - 2) : ℕ) : ℝ) := by exact_mod_cast h4_n2
    nlinarith
  let U : Finset (Fin n) := Finset.univ.filter fun u ↦ 1 ≤ u.val
  have hU_card : U.card = n - 1 := by
    have : U = Finset.univ.erase ⟨0, by omega⟩ := by
      ext ⟨v, hv⟩
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
        ne_eq, Fin.mk.injEq]
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  let T2 : Finset (Fin n × Fin n) := (U ×ˢ U).filter fun t ↦ t.1 ≠ t.2
  have hT2_card : T2.card = (n - 1) * (n - 2) := by
    have hbij : T2.card = ∑ a ∈ U, (U.erase a).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun t _ ↦ ⟨t.1, t.2⟩) ?_ ?_ ?_
      · intro ⟨a, b⟩ ht
        obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp ht
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem
        exact Finset.mem_sigma.mpr ⟨ha, Finset.mem_erase.mpr ⟨hne.symm, hb⟩⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq; rcases hEq with ⟨rfl, rfl⟩; rfl
      · rintro ⟨a, b⟩ hs
        obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hs
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨ha, Finset.mem_of_mem_erase hb⟩, (Finset.ne_of_mem_erase hb).symm⟩, rfl⟩
    rw [hbij, Finset.sum_congr rfl fun a ha ↦ by rw [Finset.card_erase_of_mem ha, hU_card],
      Finset.sum_const, hU_card, smul_eq_mul, show n - 1 - 1 = n - 2 from by omega]
  let mkC (t : Fin n × Fin n) : CSPConstraint F n :=
    { predIdx := ⟨0, by decide⟩, vars := ![t.1, t.2] }
  have hmkC_inj : Function.Injective mkC := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    have hsig := congrArg (fun c : CSPConstraint F n ↦ (⟨c.predIdx, c.vars⟩ :
      Σ idx : Fin F.length, Fin (F[idx]).arity → Fin n)) h
    have hv : (![a₁, b₁] : Fin 2 → Fin n) = ![a₂, b₂] :=
      eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
    exact Prod.ext (congrFun hv 0) (congrFun hv 1)
  let L2 : List (Fin n × Fin n) := T2.toList
  have hL2_nd : L2.Nodup := Finset.nodup_toList T2
  have hL2_len : L2.length = (n - 1) * (n - 2) := by rw [Finset.length_toList, hT2_card]
  let cs0 : List (CSPConstraint F n) := L2.map mkC
  let Φ0 : CSPInstance F := ⟨n, cs0⟩
  let x0 : CSPSetInstance F := ⟨Φ0, hL2_nd.map hmkC_inj⟩
  have hm0 : Φ0.constraints.length = (n - 1) * (n - 2) := by simp [Φ0, cs0, hL2_len]
  let aStar : Fin n → Bool := fun u ↦ decide (u.val = 0)
  have haStar_wt : IsWeightK 1 aStar := by
    change (Finset.univ.filter fun u : Fin n ↦ decide (u.val = 0) = true).card = 1
    have : (Finset.univ.filter fun u : Fin n ↦ decide (u.val = 0) = true) = {⟨0, by omega⟩} := by
      ext ⟨v, hv⟩; simp [Fin.ext_iff]
    rw [this, Finset.card_singleton]
  have heval0_star : Φ0.eval aStar = cs0.length := by
    dsimp only [Φ0]; rw [CSPInstance.eval_eq_length_filter]
    rw [List.filter_eq_self.mpr]
    intro c hc
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hmem, _⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp ht)
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem
    have e1 : aStar t.1 = false := by simp [aStar]; have := (Finset.mem_filter.mp ha).2; omega
    have e2 : aStar t.2 = false := by simp [aStar]; have := (Finset.mem_filter.mp hb).2; omega
    change nor2 (aStar ∘ ![t.1, t.2]) = true
    simp [nor2_eq, Function.comp_apply, e1, e2]
  have hmax0 : maxCSPVal 1 Φ0 = cs0.length :=
    le_antisymm (Finset.sup_le fun _ _ ↦ List.length_filter_le _ _)
      (heval0_star ▸ (minCSPVal_le_eval_and_eval_le_maxCSPVal Φ0 haStar_wt).2)
  have heval0_other : ∀ a : Fin n → Bool, IsWeightK 1 a → a ≠ aStar →
      Φ0.eval a + 2 ≤ cs0.length := by
    classical
    intro a hwt hne
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hwt
    have hau : a u = true := by
      have : u ∈ Finset.univ.filter fun v : Fin n ↦ a v = true :=
        hu_eq ▸ Finset.mem_singleton_self u
      exact (Finset.mem_filter.mp this).2
    have huU : u ∈ U := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra h0
      have hu0 : u = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      apply hne; funext v
      by_cases hv : v = u
      · subst hv; rw [hau]; simp [aStar, hu0]
      · have hfv : a v = false := by
          by_contra ht
          have hmem : v ∈ Finset.univ.filter fun x : Fin n ↦ a x = true :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false ht⟩
          rw [hu_eq] at hmem; exact hv (Finset.mem_singleton.mp hmem)
        have hv0 : v.val ≠ 0 := fun e ↦ hv (hu0 ▸ Fin.ext e)
        simp [aStar, hv0, hfv]
    have her : 2 ≤ (U.erase u).card := by rw [Finset.card_erase_of_mem huU, hU_card]; omega
    obtain ⟨x1, hx1_er⟩ := Finset.card_pos.mp (by omega : 0 < (U.erase u).card)
    obtain ⟨x2, hx2_er⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hx1_er]; omega : 0 < ((U.erase u).erase x1).card)
    have hx1U := Finset.mem_of_mem_erase hx1_er
    have hx2U := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx2_er)
    have hux1 : u ≠ x1 := (Finset.ne_of_mem_erase hx1_er).symm
    have hux2 : u ≠ x2 := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx2_er)).symm
    have h12 : x1 ≠ x2 := (Finset.ne_of_mem_erase hx2_er).symm
    have htA : (u, x1) ∈ T2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huU, hx1U⟩, hux1⟩
    have htB : (u, x2) ∈ T2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huU, hx2U⟩, hux2⟩
    have hAB_ne : mkC (u, x1) ≠ mkC (u, x2) := fun e ↦ h12 (congrArg Prod.snd (hmkC_inj e))
    have hcA_false : (F[(mkC (u, x1)).predIdx]).pred (a ∘ (mkC (u, x1)).vars) = false := by
      change nor2 (a ∘ ![u, x1]) = false; simp [nor2_eq, Function.comp_apply, hau]
    have hcB_false : (F[(mkC (u, x2)).predIdx]).pred (a ∘ (mkC (u, x2)).vars) = false := by
      change nor2 (a ∘ ![u, x2]) = false; simp [nor2_eq, Function.comp_apply, hau]
    have hsub_sat : (cs0.filter fun c ↦ (F[c.predIdx]).pred (a ∘ c.vars)).toFinset ⊆
        (cs0.toFinset.erase (mkC (u, x1))).erase (mkC (u, x2)) := fun c hc ↦ by
      rw [List.mem_toFinset, List.mem_filter] at hc
      exact Finset.mem_erase.mpr ⟨(fun e ↦ by subst e; rw [hcB_false] at hc; cases hc.2),
        Finset.mem_erase.mpr ⟨(fun e ↦ by subst e; rw [hcA_false] at hc; cases hc.2),
          List.mem_toFinset.mpr hc.1⟩⟩
    have hnd0 : cs0.Nodup := hL2_nd.map hmkC_inj
    have hmemA : mkC (u, x1) ∈ cs0.toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨(u, x1), Finset.mem_toList.mpr htA, rfl⟩)
    have hmemB : mkC (u, x2) ∈ cs0.toFinset.erase (mkC (u, x1)) :=
      Finset.mem_erase.mpr ⟨hAB_ne.symm,
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨(u, x2), Finset.mem_toList.mpr htB, rfl⟩)⟩
    have hcard_le := Finset.card_le_card hsub_sat
    rw [List.toFinset_card_of_nodup (hnd0.filter _), Finset.card_erase_of_mem hmemB,
      Finset.card_erase_of_mem hmemA, List.toFinset_card_of_nodup hnd0] at hcard_le
    have hcs0_ge2 : 2 ≤ cs0.length := by
      rw [show cs0.length = (n - 1) * (n - 2) from hm0]
      exact (by decide : 2 ≤ 9 * 8).trans (Nat.mul_le_mul (by omega) (by omega))
    change (cs0.filter fun c ↦ (F[c.predIdx]).pred (a ∘ c.vars)).length + 2 ≤ cs0.length
    omega
  let w := max (logWidth kW Φ0.scale) (logWidth 3 Φ0.scale)
  have hw_kW : logWidth kW Φ0.scale ≤ w := le_max_left _ _
  have hfit0 : InputFits w (encodeCSPInstance Φ0) :=
    (inputFits_encodeCSPInstance Φ0).mono (le_max_right _ _)
  obtain ⟨steps0, hexec0, hsteps0_le⟩ := hp x0 w hw_kW hfit0
  have hsteps0_lt : steps0 < cs0.length := by
    have hbd := hb x0 w (by dsimp [x0, Φ0]; omega) hw_kW
    have hreal : (steps0 : ℝ) < (cs0.length : ℝ) :=
      calc (steps0 : ℝ) ≤ (time x0 w : ℝ) := by exact_mod_cast hsteps0_le
        _ ≤ (K : ℝ) * (n : ℝ) ^ γ := hbd
        _ < (((n - 1) * (n - 2) : ℕ) : ℝ) := hK_lt_m
        _ = (cs0.length : ℝ) := by rw [← hm0]
    exact_mod_cast hreal
  let blockOf (j : Fin cs0.length) : Finset ℕ :=
    Finset.Ico (2 + 3 * j.val) (2 + 3 * (j.val + 1))
  have hdisj_blk : Pairwise fun j₁ j₂ : Fin cs0.length ↦ Disjoint (blockOf j₁) (blockOf j₂) := by
    intro j₁ j₂ hne
    refine Finset.disjoint_left.mpr fun a h1 h2 ↦ ?_
    simp only [blockOf, Finset.mem_Ico] at h1 h2
    have : j₁.val ≠ j₂.val := fun e ↦ hne (Fin.ext e)
    omega
  let csJ (j : Fin cs0.length) : List (CSPConstraint F n) :=
    let t := L2[j.val]'(by simpa [cs0] using j.isLt)
    cs0.set j.val (mkC (⟨0, by omega⟩, t.2))
  let ΦJ (j : Fin cs0.length) : CSPInstance F := ⟨n, csJ j⟩
  have hcsJ_len : ∀ j : Fin cs0.length, (csJ j).length = cs0.length := fun _ ↦ List.length_set
  have hcsJ_nd : ∀ j : Fin cs0.length, (csJ j).Nodup := fun j ↦ by
    let t := L2[j.val]'(by simpa [cs0] using j.isLt)
    let cNew := mkC (⟨0, by omega⟩, t.2)
    have hnot_in : cNew ∉ cs0 := fun hmem ↦ by
      obtain ⟨t', ht', hEq⟩ := List.mem_map.mp hmem
      have h0_val : t'.1 = ⟨0, by omega⟩ := congrArg Prod.fst (hmkC_inj hEq)
      have ht'U := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_toList.mp ht')).1).1
      have hge1 := (Finset.mem_filter.mp ht'U).2
      rw [h0_val] at hge1; dsimp at hge1; omega
    have hnd0 : cs0.Nodup := hL2_nd.map hmkC_inj
    rw [List.nodup_iff_injective_getElem] at hnd0 ⊢
    intro i₁ i₂ hEq
    dsimp only at hEq
    have h1 : i₁.val < cs0.length := by rw [← hcsJ_len j]; exact i₁.isLt
    have h2 : i₂.val < cs0.length := by rw [← hcsJ_len j]; exact i₂.isLt
    by_cases hi1 : i₁.val = j.val <;> by_cases hi2 : i₂.val = j.val
    · exact Fin.ext (hi1.trans hi2.symm)
    · exfalso; apply hnot_in
      have hget1 : (csJ j)[i₁.val]'i₁.isLt = cNew := by simp [csJ, hi1, cNew, t]
      have hget2 : (csJ j)[i₂.val]'i₂.isLt = cs0[i₂.val]'h2 := by
        simp [csJ, List.getElem_set_of_ne (Ne.symm hi2)]
      rw [hget1, hget2] at hEq; rw [hEq]; exact List.getElem_mem h2
    · exfalso; apply hnot_in
      have hget1 : (csJ j)[i₁.val]'i₁.isLt = cs0[i₁.val]'h1 := by
        simp [csJ, List.getElem_set_of_ne (Ne.symm hi1)]
      have hget2 : (csJ j)[i₂.val]'i₂.isLt = cNew := by simp [csJ, hi2, cNew, t]
      rw [hget1, hget2] at hEq; rw [← hEq]; exact List.getElem_mem h1
    · have hget1 : (csJ j)[i₁.val]'i₁.isLt = cs0[i₁.val]'h1 := by
        simp [csJ, List.getElem_set_of_ne (Ne.symm hi1)]
      have hget2 : (csJ j)[i₂.val]'i₂.isLt = cs0[i₂.val]'h2 := by
        simp [csJ, List.getElem_set_of_ne (Ne.symm hi2)]
      rw [hget1, hget2] at hEq
      exact Fin.ext (congrArg (Fin.val : Fin cs0.length → ℕ)
        (hnd0 (a₁ := ⟨i₁.val, h1⟩) (a₂ := ⟨i₂.val, h2⟩) hEq))
  have hin_blk : ∀ j : Fin cs0.length, ∀ idx ∈ blockOf j, idx < (encodeCSPInstance Φ0).length := by
    intro j idx hidx
    have hlen_e := (encodeCSPInstance_singlePred_getElem_eq nor2 cs0 cs0 j.val rfl
      fun _ _ _ _ ↦ rfl).1
    simp only [blockOf, Finset.mem_Ico] at hidx
    have := j.isLt; change idx < (encodeCSPInstance (CSPInstance.mk n cs0)).length; omega
  obtain ⟨j0, hj0_eq⟩ := executes_eq_of_disjoint_blocks hexec0 (Nat.le_of_lt hsteps0_lt)
    blockOf hdisj_blk hin_blk
  let xJ : CSPSetInstance F := ⟨ΦJ j0, hcsJ_nd j0⟩
  have hscale_eq : (ΦJ j0).scale = Φ0.scale := by simp [CSPInstance.scale_eq, ΦJ, Φ0, hcsJ_len]
  have hfitJ : InputFits w (encodeCSPInstance (ΦJ j0)) :=
    (inputFits_encodeCSPInstance (ΦJ j0)).mono (hscale_eq.symm ▸ le_max_right _ _)
  obtain ⟨stepsJ, hexecJ, _⟩ := hp xJ w (show logWidth kW (ΦJ j0).scale ≤ w by
    rw [hscale_eq]; exact hw_kW) hfitJ
  have henc_rel := encodeCSPInstance_singlePred_getElem_eq nor2 cs0 (csJ j0) j0.val
    (hcsJ_len j0).symm (fun i hi1 hi2 hne ↦ by simp [csJ, List.getElem_set_of_ne hne.symm])
  have hval_eq : maxCSPVal 1 (ΦJ j0) = maxCSPVal 1 Φ0 := by
    obtain ⟨t1, m1, hr1, hh1, _⟩ := hexecJ
    obtain ⟨t2, m2, hr2, hh2, _⟩ := hj0_eq (encodeCSPInstance (ΦJ j0)) henc_rel.2.1.symm
      fun idx hidx ha ↦ (henc_rel.2.2 idx hidx (by
        simp only [blockOf, Finset.mem_Ico, not_and, not_lt] at ha; omega)).symm
    exact (runs_halt_unique hr1 hh1 hr2 hh2).2.1
  have hmaxJ_lt : maxCSPVal 1 (ΦJ j0) < cs0.length := by
    rw [maxCSPVal_eq_sup]
    refine (Finset.sup_lt_iff (by omega : 0 < cs0.length)).mpr fun a ha ↦ ?_
    have hwt := mem_weightKAssignments.mp ha
    by_cases hEq : a = aStar
    · subst hEq
      let t := L2[j0.val]'(by simpa [cs0] using j0.isLt)
      let cNew := mkC (⟨0, by omega⟩, t.2)
      have hcNew_false : (F[cNew.predIdx]).pred (aStar ∘ cNew.vars) = false := by
        change nor2 (aStar ∘ ![⟨0, by omega⟩, t.2]) = false
        simp [nor2_eq, Function.comp_apply, aStar]
      have hcNew_mem : cNew ∈ csJ j0 := by
        have hltJ : j0.val < (csJ j0).length := by rw [hcsJ_len]; exact j0.isLt
        have hget : (csJ j0)[j0.val]'hltJ = cNew := by simp [csJ, cNew, t]
        rw [← hget]; exact List.getElem_mem hltJ
      have hne_self : ((csJ j0).filter fun c ↦ (F[c.predIdx]).pred (aStar ∘ c.vars)).length <
          (csJ j0).length :=
        List.length_filter_lt_length_iff_exists.mpr
          ⟨cNew, hcNew_mem, Bool.eq_false_iff.mp hcNew_false⟩
      rw [hcsJ_len] at hne_self; exact hne_self
    · have h0_le := heval0_other a hwt hEq
      have hdiff : (ΦJ j0).eval a ≤ Φ0.eval a + 1 := by
        let P (c : CSPConstraint F n) : Bool := (F[c.predIdx]).pred (a ∘ c.vars)
        have hcnt : ∀ (l : List (CSPConstraint F n)) (idx : ℕ) (v : CSPConstraint F n),
            (l.set idx v).countP P ≤ l.countP P + 1 := by
          intro l idx v
          induction l generalizing idx with
          | nil => simp
          | cons hd tl ih =>
            cases idx with
            | zero => simp [List.countP_cons]; cases P v <;> cases P hd <;> simp; omega
            | succ idx' => simp only [List.set_cons_succ, List.countP_cons]; have := ih idx'; omega
        simpa [CSPInstance.eval_eq_length_filter, ΦJ, Φ0, csJ, P,
          List.countP_eq_length_filter] using hcnt cs0 j0.val _
      omega
  rw [hmax0] at hval_eq
  omega

/-! ### 2. Section 4.2 LVWW Weighted Hyperclique Reduction (`article.tex:905–932`) -/

/-- Canonical lexicographically-first `h`-subset of `Fin ℓ` extending `P ⊆ Fin ℓ`
(`P.card ≤ h ≤ ℓ`), used to assign each degree-`≤ h` monomial to a unique hyperedge
(`article.tex:922–924`). -/
def lvwwOwner {ℓ : ℕ} (h : ℕ) (P : Finset (Fin ℓ)) : Finset (Fin ℓ) :=
  P ∪ (((Finset.univ \ P).sort (· ≤ ·)).take (h - P.card)).toFinset

/-- `lvwwOwner h P` has cardinality `h` and contains `P` whenever `P.card ≤ h ≤ ℓ`. -/
theorem lvwwOwner_card_and_subset {ℓ h : ℕ} {P : Finset (Fin ℓ)} (hP : P.card ≤ h) (hℓ : h ≤ ℓ) :
    (lvwwOwner h P).card = h ∧ P ⊆ lvwwOwner h P := by
  let rest := ((Finset.univ \ P).sort (· ≤ ·)).take (h - P.card)
  have hrest_nd : rest.Nodup := ((Finset.univ \ P).sort_nodup (· ≤ ·)).take
  have hrest_sub : rest.toFinset ⊆ Finset.univ \ P := fun x hx ↦
    (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hdisj : Disjoint P rest.toFinset :=
    Finset.disjoint_left.mpr fun x hxP hxr ↦ (Finset.mem_sdiff.mp (hrest_sub hxr)).2 hxP
  have hsort_len : ((Finset.univ \ P).sort (· ≤ ·)).length = ℓ - P.card := by
    rw [Finset.length_sort, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin]
  have hrest_len : rest.length = h - P.card := by
    rw [List.length_take, hsort_len]; omega
  refine ⟨?_, Finset.subset_union_left⟩
  dsimp only [lvwwOwner]
  rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hrest_nd, hrest_len]
  omega

/-- Valid ordered `ℓ`-tuple of `b`-element vertex blocks in `Fin n` (`article.tex:917–920`). -/
def IsLVWWClique {n ℓ b : ℕ} (f : Fin ℓ → Finset (Fin n)) : Prop :=
  (∀ i : Fin ℓ, (f i).card = b) ∧
  ∀ {i j : Fin ℓ}, i < j → ∀ u ∈ f i, ∀ v ∈ f j, u < v

/-- Local hyperedge weight `W(e)` on an `h`-subset `J ⊆ Fin ℓ` (`article.tex:922–930`): sums the
coefficients of all monomials `U ⊆ ⋃ i ∈ J, f i` with `U.card ≤ h` whose canonical owner
`lvwwOwner h {i ∈ J | (U ∩ f i).Nonempty}` equals `J`. -/
noncomputable def lvwwEdgeWeight {F : ConstraintFamily} (Φ : CSPInstance F) {ℓ : ℕ} (h : ℕ)
    (J : Finset (Fin ℓ)) (f : Fin ℓ → Finset (Fin Φ.n)) : ℤ :=
  let S_J := J.biUnion f
  ∑ U ∈ S_J.powerset.filter (fun U ↦
      U.card ≤ h ∧ lvwwOwner h (J.filter fun i ↦ (U ∩ f i).Nonempty) = J),
    (cspCharPoly Φ).coeff (Finsupp.indicator U (fun _ _ ↦ 1))

/-- Section 4.2 LVWW weighted hyperclique reduction (`article.tex:905–932`): for any constraint
family `F` with `familyMaxArity F ≤ h`, any `Φ : CSPInstance F`, and any `h ≤ ℓ` with `ℓ * b = k`
and `1 ≤ b`, valid ordered `ℓ`-cliques biject with `k`-subsets of `Fin Φ.n` and their sum of local
`h`-uniform edge weights equals the exact CSP evaluation `Φ.eval (decide (· ∈ S))`. -/
theorem lvww_hyperclique_bijection_and_weight_eq {F : ConstraintFamily} {h ℓ b k : ℕ}
    (har : familyMaxArity F ≤ h) (hhℓ : h ≤ ℓ) (hb : 1 ≤ b) (hkb : ℓ * b = k)
    (Φ : CSPInstance F) :
    (∀ S ∈ (Finset.univ : Finset (Fin Φ.n)).powersetCard k,
      ∃! f : Fin ℓ → Finset (Fin Φ.n), IsLVWWClique (b := b) f ∧ Finset.univ.biUnion f = S) ∧
    ∀ f : Fin ℓ → Finset (Fin Φ.n), IsLVWWClique (b := b) f →
      (Finset.univ.biUnion f).card = k ∧
      ∑ J ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard h, lvwwEdgeWeight Φ h J f =
        (Φ.eval (fun u ↦ decide (u ∈ Finset.univ.biUnion f)) : ℤ) := by
  have hdisj_of : ∀ {f : Fin ℓ → Finset (Fin Φ.n)}, IsLVWWClique (b := b) f →
      ∀ {i j : Fin ℓ}, i ≠ j → Disjoint (f i) (f j) := fun {_} hf {i j} hij ↦
    Finset.disjoint_left.mpr fun u hui huj ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact lt_irrefl u (hf.2 hlt u hui u huj)
      · exact lt_irrefl u (hf.2 hgt u huj u hui)
  have hcard_of : ∀ {f : Fin ℓ → Finset (Fin Φ.n)}, IsLVWWClique (b := b) f →
      (Finset.univ.biUnion f).card = k := fun hf ↦ by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj_of hf hij)]
    simp [hf.1, hkb]
  constructor
  · intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    let L := S.sort (· ≤ ·)
    have hL_len : L.length = k := (Finset.length_sort (· ≤ ·)).trans hScard
    have hL_pw : L.Pairwise (· < ·) := by
      have hle := S.pairwise_sort (· ≤ ·); have hnd := S.sort_nodup (· ≤ ·)
      rw [List.Nodup] at hnd
      rw [List.pairwise_iff_getElem] at hle hnd ⊢
      exact fun a b ha hb hab ↦ lt_of_le_of_ne (hle a b ha hb hab) (hnd a b ha hb hab)
    let f0 (i : Fin ℓ) : Finset (Fin Φ.n) :=
      (Finset.univ : Finset (Fin b)).image fun t ↦
        L[i.val * b + t.val]'(by
          have : i.val * b + t.val < (i.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
          have : (i.val + 1) * b ≤ ℓ * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt i.isLt)
          omega)
    have hf0_clq : IsLVWWClique (b := b) f0 := by
      refine ⟨fun i ↦ ?_, fun {i j} hij u hu v hv ↦ ?_⟩
      · rw [Finset.card_image_of_injective]
        · simp
        · intro t₁ t₂ hEq
          have hnd : L.Nodup := S.sort_nodup (· ≤ ·)
          rw [List.nodup_iff_injective_getElem] at hnd
          have hi1 : i.val * b + t₁.val < L.length := by
            have : i.val * b + t₁.val < (i.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
            have : (i.val + 1) * b ≤ ℓ * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt i.isLt)
            omega
          have hi2 : i.val * b + t₂.val < L.length := by
            have : i.val * b + t₂.val < (i.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
            have : (i.val + 1) * b ≤ ℓ * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt i.isLt)
            omega
          have h1 := congrArg Fin.val (hnd (a₁ := ⟨i.val * b + t₁.val, hi1⟩)
            (a₂ := ⟨i.val * b + t₂.val, hi2⟩) hEq)
          exact Fin.ext (by dsimp at h1; omega)
      · obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp hv
        refine List.pairwise_iff_getElem.mp hL_pw _ _ _ _ ?_
        have hlt : i.val + 1 ≤ j.val := Nat.succ_le_of_lt (Fin.lt_def.mp hij)
        have : (i.val + 1) * b ≤ j.val * b := Nat.mul_le_mul_right b hlt
        rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hf0_un : Finset.univ.biUnion f0 = S := by
      ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, f0, Finset.mem_image]
      constructor
      · rintro ⟨i, t, rfl⟩; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      · intro hu
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hu)
        change idx < L.length at hidx
        have hq : idx / b < ℓ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        have hr : idx % b < b := Nat.mod_lt idx (by omega)
        refine ⟨⟨idx / b, hq⟩, ⟨idx % b, hr⟩, ?_⟩
        congr 1; rw [Nat.mul_comm]; exact Nat.div_add_mod idx b
    refine ⟨f0, ⟨hf0_clq, hf0_un⟩, fun f ⟨hf_clq, hf_un⟩ ↦ ?_⟩
    funext i
    have hrank : ∀ (g : Fin ℓ → Finset (Fin Φ.n)), IsLVWWClique (b := b) g →
        Finset.univ.biUnion g = S → ∀ j : Fin ℓ, ∀ u ∈ g j,
        (S.filter fun x ↦ x < u).card ∈ Finset.Ico (j.val * b) ((j.val + 1) * b) := by
      intro g hg hg_un j u huj
      have hlo : (Finset.univ.filter fun j' : Fin ℓ ↦ j' < j).biUnion g ⊆
          S.filter fun x ↦ x < u := fun x hx ↦ by
        obtain ⟨j', hj', hxj'⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_filter.mpr ⟨hg_un ▸ Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hxj'⟩,
          hg.2 (Finset.mem_filter.mp hj').2 x hxj' u huj⟩
      have hhi : S.filter (fun x ↦ x < u) ⊆
          ((Finset.univ.filter fun j' : Fin ℓ ↦ j' ≤ j).biUnion g).erase u := fun x hx ↦ by
        obtain ⟨hxS, hxu⟩ := Finset.mem_filter.mp hx
        obtain ⟨j', _, hxj'⟩ := Finset.mem_biUnion.mp (hg_un.symm ▸ hxS)
        refine Finset.mem_erase.mpr ⟨ne_of_lt hxu, Finset.mem_biUnion.mpr
          ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hxj'⟩⟩
        by_contra hnot
        exact lt_asymm hxu (hg.2 (lt_of_not_ge hnot) u huj x hxj')
      have hlo_c : ((Finset.univ.filter fun j' : Fin ℓ ↦ j' < j).biUnion g).card = j.val * b := by
        rw [Finset.card_biUnion (fun a _ c _ hac ↦ hdisj_of hg hac)]
        have hc : (Finset.univ.filter fun j' : Fin ℓ ↦ j' < j).card = j.val := by
          have : (Finset.univ.filter fun j' : Fin ℓ ↦ j' < j) =
              (Finset.range j.val).attach.image fun t ↦
                ⟨t.1, lt_trans (Finset.mem_range.mp t.2) j.isLt⟩ := by
            ext ⟨v, hv⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
              Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.mk.injEq]
            exact ⟨fun h ↦ ⟨v, h, rfl⟩, fun ⟨_, h, e⟩ ↦ e ▸ h⟩
          rw [this, Finset.card_image_of_injective _ (fun a b e ↦ Subtype.ext (congrArg Fin.val e))]
          simp
        simp [hg.1, hc]
      have hhi_c : (((Finset.univ.filter fun j' : Fin ℓ ↦ j' ≤ j).biUnion g).erase u).card =
          (j.val + 1) * b - 1 := by
        have hu_in : u ∈ (Finset.univ.filter fun j' : Fin ℓ ↦ j' ≤ j).biUnion g :=
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, huj⟩
        rw [Finset.card_erase_of_mem hu_in,
          Finset.card_biUnion (fun a _ c _ hac ↦ hdisj_of hg hac)]
        have hc : (Finset.univ.filter fun j' : Fin ℓ ↦ j' ≤ j).card = j.val + 1 := by
          have : (Finset.univ.filter fun j' : Fin ℓ ↦ j' ≤ j) =
              (Finset.range (j.val + 1)).attach.image fun t ↦
                ⟨t.1, by have := Finset.mem_range.mp t.2; have := j.isLt; omega⟩ := by
            ext ⟨v, hv⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
              Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.mk.injEq]
            exact ⟨fun h ↦ ⟨v, by omega, rfl⟩, fun ⟨_, h, e⟩ ↦ by omega⟩
          rw [this, Finset.card_image_of_injective _ (fun a b e ↦ Subtype.ext (congrArg Fin.val e))]
          simp
        simp [hg.1, hc]
      have h1 := Finset.card_le_card hlo; rw [hlo_c] at h1
      have h2 := Finset.card_le_card hhi; rw [hhi_c] at h2
      have hpos : 0 < (j.val + 1) * b := Nat.mul_pos (Nat.succ_pos _) hb
      exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
    ext u
    constructor
    · intro huf
      have huS : u ∈ S := hf_un ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, huf⟩
      obtain ⟨j, _, huj⟩ := Finset.mem_biUnion.mp (hf0_un.symm ▸ huS)
      have h1 := Finset.mem_Ico.mp (hrank f hf_clq hf_un i u huf)
      have h2 := Finset.mem_Ico.mp (hrank f0 hf0_clq hf0_un j u huj)
      have hij : i = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (i.val + 1) * b ≤ j.val * b := Nat.mul_le_mul_right b (Fin.lt_def.mp hlt)
          omega
        · have : (j.val + 1) * b ≤ i.val * b := Nat.mul_le_mul_right b (Fin.lt_def.mp hgt)
          omega
      rwa [hij]
    · intro huf0
      have huS : u ∈ S := hf0_un ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, huf0⟩
      obtain ⟨j, _, huj⟩ := Finset.mem_biUnion.mp (hf_un.symm ▸ huS)
      have h1 := Finset.mem_Ico.mp (hrank f0 hf0_clq hf0_un i u huf0)
      have h2 := Finset.mem_Ico.mp (hrank f hf_clq hf_un j u huj)
      have hij : i = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (i.val + 1) * b ≤ j.val * b := Nat.mul_le_mul_right b (Fin.lt_def.mp hlt)
          omega
        · have : (j.val + 1) * b ≤ i.val * b := Nat.mul_le_mul_right b (Fin.lt_def.mp hgt)
          omega
      rwa [hij]
  · intro f hf
    refine ⟨hcard_of hf, ?_⟩
    let S := Finset.univ.biUnion f
    let a : Fin Φ.n → Bool := fun u ↦ decide (u ∈ S)
    have hcoeff_list : ∀ (l : List (MvPolynomial (Fin Φ.n) ℤ)) (m : Fin Φ.n →₀ ℕ),
        l.sum.coeff m = (l.map fun p ↦ p.coeff m).sum := by
      intro l m
      induction l with
      | nil => simp
      | cons hd tl ih =>
        rw [List.sum_cons, List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, ih]
    have hcoeff_zero : ∀ U : Finset (Fin Φ.n), h < U.card →
        (cspCharPoly Φ).coeff (Finsupp.indicator U (fun _ _ ↦ 1)) = 0 := by
      intro U hU
      rw [cspCharPoly_eq]
      rw [hcoeff_list, List.map_map]
      refine List.sum_eq_zero fun v hv ↦ ?_
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
      dsimp only [Function.comp_apply]
      rw [charPoly_comp_eq, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun A _ ↦ ?_
      rw [prod_X_eq_monomial_indicator, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      split_ifs with hEq
      · exfalso
        have hEqSet : A.image c.vars = U := by
          ext u; have := DFunLike.congr_fun hEq u
          simp only [Finsupp.indicator_apply] at this; split_ifs at this <;> tauto
        have hle : U.card ≤ h := by
          rw [← hEqSet]
          exact Finset.card_image_le.trans
            ((Finset.card_le_univ A).trans
              (by simpa [Fintype.card_fin] using
                (arity_get_le_familyMaxArity F c.predIdx).trans har))
        omega
      · rfl
    have hml : IsMultilinearIntPoly (cspCharPoly Φ) := by
      rw [cspCharPoly_eq]
      have hlist : ∀ l : List (MvPolynomial (Fin Φ.n) ℤ),
          (∀ p ∈ l, IsMultilinearIntPoly p) → IsMultilinearIntPoly l.sum := by
        intro l hl
        induction l with
        | nil => exact IsMultilinearIntPoly.zero
        | cons hd tl ih =>
          rw [List.sum_cons]
          exact (hl hd List.mem_cons_self).add (ih fun p hp ↦ hl p (List.mem_cons_of_mem hd hp))
      refine hlist _ fun p hp ↦ ?_
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
      exact isMultilinearIntPoly_charPoly _
    have heval_sum : (Φ.eval a : ℤ) =
        ∑ U ∈ S.powerset.filter (fun U ↦ U.card ≤ h),
          (cspCharPoly Φ).coeff (Finsupp.indicator U (fun _ _ ↦ 1)) := by
      rw [← eval_cspCharPoly Φ a, MvPolynomial.eval_eq]
      have hsupp_eq : ∑ m ∈ (cspCharPoly Φ).support,
          (cspCharPoly Φ).coeff m * ∏ i ∈ m.support, boolToInt (a i) ^ m i =
        ∑ U ∈ S.powerset,
          (cspCharPoly Φ).coeff (Finsupp.indicator U (fun _ _ ↦ 1)) := by
        let toInd (U : Finset (Fin Φ.n)) : Fin Φ.n →₀ ℕ := Finsupp.indicator U (fun _ _ ↦ 1)
        have htoInd_supp : ∀ U : Finset (Fin Φ.n), (toInd U).support = U := fun U ↦ by
          ext i; simp only [toInd, Finsupp.mem_support_iff, Finsupp.indicator_apply]
          split_ifs <;> simp [*]
        have htoInd_inj : Function.Injective toInd := fun U₁ U₂ h ↦ by
          rw [← htoInd_supp U₁, ← htoInd_supp U₂, h]
        have hterm : ∀ U : Finset (Fin Φ.n),
            (∏ i ∈ (toInd U).support, boolToInt (a i) ^ toInd U i) = if U ⊆ S then 1 else 0 := by
          intro U
          rw [htoInd_supp U]
          by_cases hUS : U ⊆ S
          · rw [ite_eq_left hUS]
            refine Finset.prod_eq_one fun i hiU ↦ ?_
            simp [toInd, hiU, a, hUS hiU]
          · rw [ite_eq_right hUS]
            obtain ⟨u, huU, huS⟩ := Finset.not_subset.mp hUS
            refine Finset.prod_eq_zero huU ?_
            simp [toInd, huU, a, huS]
        have hml_ind : ∀ m ∈ (cspCharPoly Φ).support, toInd m.support = m := by
          intro m hm
          ext i
          simp only [toInd, Finsupp.indicator_apply, Finsupp.mem_support_iff]
          split_ifs with hi
          · have h1 := (isMultilinearIntPoly_iff _).mp hml m hm i; omega
          · push Not at hi; exact hi.symm
        have hsupp_sub : (cspCharPoly Φ).support ⊆
            (Finset.univ : Finset (Finset (Fin Φ.n))).image toInd := fun m hm ↦
          Finset.mem_image.mpr ⟨m.support, Finset.mem_univ _, hml_ind m hm⟩
        have h1 : ∑ m ∈ (cspCharPoly Φ).support,
            (cspCharPoly Φ).coeff m * ∏ i ∈ m.support, boolToInt (a i) ^ m i =
          ∑ U : Finset (Fin Φ.n),
            (cspCharPoly Φ).coeff (toInd U) *
              ∏ i ∈ (toInd U).support, boolToInt (a i) ^ toInd U i := by
          rw [Finset.sum_subset hsupp_sub (fun m _ hm ↦ by
                have hc0 : (cspCharPoly Φ).coeff m = 0 := by
                  by_contra hne; exact hm (MvPolynomial.mem_support_iff.mpr hne)
                rw [hc0, zero_mul]),
            Finset.sum_image (fun U₁ _ U₂ _ h ↦ htoInd_inj h)]
        rw [h1]
        simp_rw [hterm, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext U; simp
      rw [hsupp_eq]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun U hU hnot ↦ ?_
      have hgt : h < U.card := by
        by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨hU, Nat.le_of_not_lt hle⟩)
      exact hcoeff_zero U hgt
    rw [heval_sum]
    let parts (U : Finset (Fin Φ.n)) : Finset (Fin ℓ) :=
      Finset.univ.filter fun i ↦ (U ∩ f i).Nonempty
    have hparts_card : ∀ U ∈ S.powerset.filter (fun U ↦ U.card ≤ h), (parts U).card ≤ h := by
      intro U hU
      have hUh := (Finset.mem_filter.mp hU).2
      have hmap : ∀ i ∈ parts U, ∃ u ∈ U, u ∈ f i := fun i hi ↦ by
        obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hi).2
        exact ⟨u, (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hu).2⟩
      choose pick hpickU hpickf using hmap
      have hinj : ∀ i₁ (h1 : i₁ ∈ parts U) i₂ (h2 : i₂ ∈ parts U),
          pick i₁ h1 = pick i₂ h2 → i₁ = i₂ := fun i₁ h1 i₂ h2 hEq ↦ by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj_of hf hne) (hpickf i₁ h1) (hEq ▸ hpickf i₂ h2)
      have hle : (parts U).card ≤ U.card := by
        have hsub : (parts U).attach.image (fun i ↦ pick i.1 i.2) ⊆ U := fun u hu ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hpickU i.1 i.2
        calc (parts U).card = (parts U).attach.card := (Finset.card_attach).symm
          _ = ((parts U).attach.image fun i ↦ pick i.1 i.2).card :=
              (Finset.card_image_of_injective _ fun a b e ↦
                Subtype.ext (hinj a.1 a.2 b.1 b.2 e)).symm
          _ ≤ U.card := Finset.card_le_card hsub
      exact hle.trans hUh
    have hparts_local : ∀ (J : Finset (Fin ℓ)) (U : Finset (Fin Φ.n)),
        U ⊆ J.biUnion f → (J.filter fun i ↦ (U ∩ f i).Nonempty) = parts U := by
      intro J U hUJ
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, parts]
      refine ⟨fun h ↦ h.2, fun hne ↦ ⟨?_, hne⟩⟩
      obtain ⟨u, hu⟩ := hne
      obtain ⟨j, hjJ, huj⟩ := Finset.mem_biUnion.mp (hUJ (Finset.mem_inter.mp hu).1)
      have hij : i = j := by
        by_contra hne'
        exact Finset.disjoint_left.mp (hdisj_of hf hne') (Finset.mem_inter.mp hu).2 huj
      rwa [hij]
    have hown_sub : ∀ U ∈ S.powerset.filter (fun U ↦ U.card ≤ h),
        U ⊆ (lvwwOwner h (parts U)).biUnion f := by
      intro U hU u huU
      have huS : u ∈ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1 huU
      obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp huS
      have hiP : i ∈ parts U :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, Finset.mem_inter.mpr ⟨huU, hui⟩⟩⟩
      exact Finset.mem_biUnion.mpr ⟨i, (lvwwOwner_card_and_subset (hparts_card U hU) hhℓ).2 hiP,
        hui⟩
    have hfib : ∀ J ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard h,
        ((J.biUnion f).powerset.filter fun U ↦
          U.card ≤ h ∧ lvwwOwner h (J.filter fun i ↦ (U ∩ f i).Nonempty) = J) =
        (S.powerset.filter fun U ↦ U.card ≤ h).filter fun U ↦ lvwwOwner h (parts U) = J := by
      intro J _
      ext U; simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hUJ, hUh, hown⟩
        have hUS : U ⊆ S := hUJ.trans (Finset.biUnion_subset_biUnion_of_subset_left f
          (Finset.subset_univ J))
        rw [hparts_local J U hUJ] at hown
        exact ⟨⟨hUS, hUh⟩, hown⟩
      · rintro ⟨⟨hUS, hUh⟩, hown⟩
        have hUJ : U ⊆ J.biUnion f :=
          hown ▸ hown_sub U (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUS, hUh⟩)
        exact ⟨hUJ, hUh, by rw [hparts_local J U hUJ]; exact hown⟩
    have hsum_eq : ∑ J ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard h, lvwwEdgeWeight Φ h J f =
        ∑ J ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard h,
          ∑ U ∈ (S.powerset.filter fun U ↦ U.card ≤ h).filter (fun U ↦ lvwwOwner h (parts U) = J),
            (cspCharPoly Φ).coeff (Finsupp.indicator U (fun _ _ ↦ 1)) :=
      Finset.sum_congr rfl fun J hJ ↦ by dsimp only [lvwwEdgeWeight]; rw [hfib J hJ]
    rw [hsum_eq]
    exact Finset.sum_fiberwise_of_maps_to (fun U hU ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (lvwwOwner_card_and_subset (hparts_card U hU) hhℓ).1⟩) _

/-! ### 3. Combined Theorem 4.3, Theorem 1.2, and Non-Degenerate Witnesses -/

/-- **Theorem 4.3** (`article.tex:476–483`, *Boolean Constraint Optimization Algorithms*):
for every Boolean constraint family `F` and every weight parameter `k : ℕ`:
1. if `familyDegree F ≤ 1`, `maxCSP_k(F)` and `minCSP_k(F)` are solvable in `O(m + n)` Word-RAM
   time;
2. if `familyMaxArity F ≤ 2` and `3 ≤ k`, then for every `γ > quadOmega k = ω(⌊k/3⌋, ⌈k/3⌉,
   ⌈(k-1)/3⌉)`, `maxCSP_k(F)` and `minCSP_k(F)` on duplicate-free constraint sets are solvable in
   `O(n^γ)` Word-RAM time (and for `k = 2`, in `O(n^2)` time matching `quadOmega 2 = 2`);
3. for arbitrary `F` and `k`, `maxCSP_k(F)` and `minCSP_k(F)` are solvable in `O(m + n^k)` Word-RAM
   time (and in `O(n^k)` time on duplicate-free constraint sets whenever `familyMaxArity F ≤ k`). -/
theorem csp_algorithms (F : ConstraintFamily) (k : ℕ) :
    (familyDegree F ≤ 1 →
      MaxCSPInLinearPlusRate F k 1 ∧ MinCSPInLinearPlusRate F k 1) ∧
    (familyMaxArity F ≤ 2 → 3 ≤ k → ∀ γ : ℝ, quadOmega k < γ →
      MaxCSPSetAtRate F k γ ∧ MinCSPSetAtRate F k γ) ∧
    (familyMaxArity F ≤ 2 → k = 2 →
      MaxCSPSetAtRate F 2 2 ∧ MinCSPSetAtRate F 2 2) ∧
    (MaxCSPInLinearPlusRate F k (k : ℝ) ∧ MinCSPInLinearPlusRate F k (k : ℝ)) ∧
    (familyMaxArity F ≤ k →
      MaxCSPSetAtRate F k (k : ℝ) ∧ MinCSPSetAtRate F k (k : ℝ)) :=
  ⟨fun hdeg ↦ ⟨maxCSPInLinearPlusRate_of_familyDegree_le_one k hdeg,
               minCSPInLinearPlusRate_of_familyDegree_le_one k hdeg⟩,
   fun har hk γ hγ ↦ ⟨maxCSPSetAtRate_of_familyMaxArity_le_two hk har hγ,
                      minCSPSetAtRate_of_familyMaxArity_le_two hk har hγ⟩,
   fun har _ ↦ ⟨by simpa using maxCSPSetAtRate_self (F := F) 2 har,
                by simpa using minCSPSetAtRate_self (F := F) 2 har⟩,
   ⟨maxCSPInLinearPlusRate_self F k, minCSPInLinearPlusRate_self F k⟩,
   fun har ↦ ⟨maxCSPSetAtRate_self k har, minCSPSetAtRate_self k har⟩⟩

/-- **Theorem 1.2** (`article.tex:170–177`, *Classification of Boolean Constraint Optimization
Problems*): combines **Theorem 4.2** (`csp_hardness`) and **Theorem 4.3** (`csp_algorithms`) into
the complete three-regime fine-grained classification governed by `d = familyDegree F`:
1. `d ≤ 1`: linear time `O(m + n)`;
2. `d = 2`: `k`-Clique lower bound `Ω(n^{(ω/3 - ε) k})` (`k ≥ 3`) matched on arity-`≤ 2` constraint
   families by `O(n^{ω(⌊k/3⌋, ⌈k/3⌉, ⌈(k-1)/3⌉) + ε})` (`k ≥ 3`, with
   `not_maxCSPSetAtRate_sort4_lt_four` showing that `familyMaxArity F ≤ 2` is necessary on set
   instances for `k = 3`);
3. `d ≥ 3`: `3`-uniform `k`-Hyperclique lower bound `Ω(n^{(1 - ε) k})` (`k ≥ 4`) matched by
   `O(m + n^k)` brute force. -/
theorem main_csp_classification (F : ConstraintFamily) (k : ℕ) :
    (familyDegree F ≤ 1 →
      MaxCSPInLinearPlusRate F k 1 ∧ MinCSPInLinearPlusRate F k 1) ∧
    (familyDegree F = 2 → 2 < k →
      (PartiteHypercliqueConjecture 2 k → ∀ ε : ℝ, 0 < ε →
        ¬ MaxCSPSetAtRate F k ((matMulOmega / 3 - ε) * (k : ℝ)) ∧
        ¬ MinCSPSetAtRate F k ((matMulOmega / 3 - ε) * (k : ℝ))) ∧
      (familyMaxArity F ≤ 2 → ∀ γ : ℝ, quadOmega k < γ →
        MaxCSPSetAtRate F k γ ∧ MinCSPSetAtRate F k γ)) ∧
    (3 ≤ familyDegree F → 3 < k →
      (PartiteHypercliqueConjecture 3 k → ∀ ε : ℝ, 0 < ε →
        ¬ MaxCSPInLinearPlusRate F k ((1 - ε) * (k : ℝ)) ∧
        ¬ MinCSPInLinearPlusRate F k ((1 - ε) * (k : ℝ))) ∧
      (MaxCSPInLinearPlusRate F k (k : ℝ) ∧ MinCSPInLinearPlusRate F k (k : ℝ))) := by
  refine ⟨fun h1 ↦ (csp_algorithms F k).1 h1, fun h2 hk ↦ ⟨fun hH ε hε ↦ ?_, fun har γ hγ ↦ ?_⟩,
    fun h3 hk ↦ ⟨fun hH ε hε ↦ ?_, (csp_algorithms F k).2.2.2.1⟩⟩
  · have hh := (csp_hardness F k).1 h2 hk hH ε hε
    exact ⟨hh.1, hh.2.1⟩
  · exact (csp_algorithms F k).2.1 har hk γ hγ
  · have hh := (csp_hardness F k).2 h3 hk hH ε hε
    exact ⟨hh.1, hh.2.1⟩

/-- Unconditional non-degenerate witnesses for all three regimes of Theorems 4.3 and 1.2:
1. degree `1` (`x ↦ x 0`, `k = 3`),
2. degree `2`, arity `2` (`MaxCut(3)` with `F = [xor2]`, `k = 3`, `γ = quadOmega 3 + 1`),
3. degree `3` (`F = [and3]`, `k = 4`). -/
theorem csp_algorithms_nondegenerate_witnesses :
    (let F1 : ConstraintFamily := [ConstraintPred.mk 1 (fun x ↦ x 0)];
      familyDegree F1 = 1 ∧ MaxCSPInLinearPlusRate F1 3 1 ∧ MinCSPInLinearPlusRate F1 3 1) ∧
    (let F2 : ConstraintFamily := [ConstraintPred.mk 2 xor2];
      familyDegree F2 = 2 ∧ familyMaxArity F2 = 2 ∧
      MaxCSPSetAtRate F2 3 (quadOmega 3 + 1) ∧ MinCSPSetAtRate F2 3 (quadOmega 3 + 1)) ∧
    (let F3 : ConstraintFamily := [ConstraintPred.mk 3 and3];
      familyDegree F3 = 3 ∧ MaxCSPInLinearPlusRate F3 4 4 ∧ MinCSPInLinearPlusRate F3 4 4) := by
  refine ⟨?_, ?_, ?_⟩
  · have hd : familyDegree [ConstraintPred.mk 1 fun x ↦ x 0] = 1 := by
      have : charDeg (fun x : Fin 1 → Bool ↦ x 0) = 1 := by rw [charDeg_eq_sup]; decide
      simp [this]
    exact ⟨hd, (csp_algorithms _ 3).1 hd.le⟩
  · have hd : familyDegree [ConstraintPred.mk 2 xor2] = 2 := by
      have : charDeg xor2 = 2 := by rw [charDeg_eq_sup]; decide
      simp [this]
    exact ⟨hd, rfl, (csp_algorithms _ 3).2.1 le_rfl (by decide) _ (by linarith)⟩
  · have hd : familyDegree [ConstraintPred.mk 3 and3] = 3 := by
      have : charDeg and3 = 3 := by rw [charDeg_eq_sup]; decide
      simp [this]
    exact ⟨hd, by simpa using (csp_algorithms _ 4).2.2.2.1⟩

end Papers.arxiv_2505_17314

end

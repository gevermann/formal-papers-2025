module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongnuan Tian, Rob Shone, "Stochastic
   dynamic job scheduling with interruptible setup and processing times: An approach based on
   queueing control", arXiv:2509.06578, https://arxiv.org/abs/2509.06578. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06578.Network

/-!
# Uniformized Transition Rates and Single-Step Probabilities

Off-diagonal rates, outgoing transition rates, finite transition supports, and uniformized
single-step transition probabilities $p_{\mathbf{x},\mathbf{y}}(a)$ (`arXiv:2509.06578`).

## Main declarations

* `Papers.arxiv_2509_06578.SchedulingNetwork.offDiagRate`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.totalOutRate`: off-diagonal and total transition
  rates.
* `Papers.arxiv_2509_06578.SchedulingNetwork.stepSupport`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.stepProb`: finite one-step support and uniformized
  transition probabilities $p_{\mathbf{x},\mathbf{y}}(a)$.

## Source correspondence

* Section 2, Equation `\label{trans_prob_eqn}` of
  `Tian_Shone_2025.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_06578

open SimpleGraph

section UniformizedTransitions

variable {V : Type*} [Fintype V]

/-- Off-diagonal rate $q_{\mathbf{x},\mathbf{y}}(a)$ before multiplying by $\Delta$. -/
noncomputable def SchedulingNetwork.offDiagRate (P : SchedulingNetwork V) (x : State P)
    (a : V) (y : State P) : ℝ := by
  classical
  exact
    (∑ i : P.DemandPoint, if y = x.incrQueue P i then P.lam i else 0) +
    (if hD : x.loc ∈ P.demandPoints then
      if a = x.loc ∧ 0 < x.queue ⟨x.loc, hD⟩ ∧ y = x.decrQueue P ⟨x.loc, hD⟩ then
        P.mu ⟨x.loc, hD⟩
      else 0
    else 0) +
    (if P.graph.Adj x.loc a ∧ y = x.moveTo P a then P.switchRate else 0)

lemma SchedulingNetwork.offDiagRate_self (P : SchedulingNetwork V) (x : State P) (a : V) :
    P.offDiagRate x a x = 0 := by
  classical
  have harr : ∀ i : P.DemandPoint, x ≠ x.incrQueue P i := by
    intro i heq
    have hq := congr_fun (congr_arg State.queue heq) i
    simp at hq
  have hserv : ∀ (hD : x.loc ∈ P.demandPoints),
      ¬ (a = x.loc ∧ 0 < x.queue ⟨x.loc, hD⟩ ∧ x = x.decrQueue P ⟨x.loc, hD⟩) := by
    rintro hD ⟨_, hpos, heq⟩
    have hq := congr_fun (congr_arg State.queue heq) ⟨x.loc, hD⟩
    simp only [State.decrQueue_queue_same] at hq
    omega
  have hsw : ¬ (P.graph.Adj x.loc a ∧ x = x.moveTo P a) := by
    rintro ⟨hadj, heq⟩
    have hloc := congr_arg State.loc heq
    simp only [State.moveTo_loc] at hloc
    exact P.graph.loopless.irrefl x.loc (hloc ▸ hadj)
  unfold SchedulingNetwork.offDiagRate
  simp [harr, hserv, hsw]

lemma SchedulingNetwork.offDiagRate_nonneg (P : SchedulingNetwork V) (x : State P) (a : V)
    (y : State P) : 0 ≤ P.offDiagRate x a y := by
  classical
  unfold SchedulingNetwork.offDiagRate
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> linarith [P.lam_pos i]
  · by_cases hD : x.loc ∈ P.demandPoints
    · rw [dite_eq_left hD]
      split_ifs
      · exact le_of_lt (P.mu_pos ⟨x.loc, hD⟩)
      · exact le_rfl
    · rw [dite_eq_right hD]
  · split_ifs
    · exact le_of_lt P.switchRate_pos
    · exact le_rfl

/-- Finite support set of states reachable from `x` in at most one uniformized step under `a`. -/
noncomputable def SchedulingNetwork.stepSupport (P : SchedulingNetwork V) (x : State P)
    (a : V) : Finset (State P) := by
  classical
  exact insert x (insert (x.moveTo P a)
    ((Finset.univ.image (x.incrQueue P)) ∪ (Finset.univ.image (x.decrQueue P))))

lemma SchedulingNetwork.mem_stepSupport_self (P : SchedulingNetwork V) (x : State P) (a : V) :
    x ∈ P.stepSupport x a := by
  classical
  simp [SchedulingNetwork.stepSupport]

lemma SchedulingNetwork.mem_stepSupport_iff (P : SchedulingNetwork V) {x : State P} {a : V}
    {y : State P} :
    y ∈ P.stepSupport x a ↔
      y = x ∨ y = x.moveTo P a ∨
        (∃ i : P.DemandPoint, x.incrQueue P i = y) ∨
        (∃ i : P.DemandPoint, x.decrQueue P i = y) := by
  classical
  simp [SchedulingNetwork.stepSupport]

lemma SchedulingNetwork.offDiagRate_eq_zero_of_notMem_stepSupport (P : SchedulingNetwork V)
    {x : State P} {a : V} {y : State P} (hy : y ∉ P.stepSupport x a) :
    P.offDiagRate x a y = 0 := by
  classical
  have h1 : ∀ i : P.DemandPoint, y ≠ x.incrQueue P i := by
    intro i rfl
    apply hy
    simp [SchedulingNetwork.stepSupport]
  have h2 : ∀ i : P.DemandPoint, y ≠ x.decrQueue P i := by
    intro i rfl
    apply hy
    simp [SchedulingNetwork.stepSupport]
  have h3 : y ≠ x.moveTo P a := by
    rintro rfl
    apply hy
    simp [SchedulingNetwork.stepSupport]
  unfold SchedulingNetwork.offDiagRate
  have hserv : (if hD : x.loc ∈ P.demandPoints then
      if a = x.loc ∧ 0 < x.queue ⟨x.loc, hD⟩ ∧ y = x.decrQueue P ⟨x.loc, hD⟩ then
        P.mu ⟨x.loc, hD⟩ else 0 else 0) = 0 := by
    split_ifs with hD hcond
    · exact absurd hcond.2.2 (h2 ⟨x.loc, hD⟩)
    · rfl
    · rfl
  rw [hserv]
  simp [h1, h3]

/-- Service-completion rate contribution $\mu_i \cdot \mathrm{val}(i)$ when
$v(\mathbf{x}) = i \in D$, $a = v(\mathbf{x})$, and $x_i > 0$, and $0$ otherwise. -/
noncomputable def SchedulingNetwork.serviceOutTerm (P : SchedulingNetwork V) (x : State P)
    (a : V) (val : P.DemandPoint → ℝ) : ℝ := by
  classical
  exact if hD : x.loc ∈ P.demandPoints then
    if a = x.loc ∧ 0 < x.queue ⟨x.loc, hD⟩ then
      P.mu ⟨x.loc, hD⟩ * val ⟨x.loc, hD⟩
    else 0
  else 0

lemma SchedulingNetwork.serviceOutTerm_of_serve (P : SchedulingNetwork V) {x : State P} {a : V}
    (hD : x.loc ∈ P.demandPoints) (ha : a = x.loc) (hq : 0 < x.queue ⟨x.loc, hD⟩)
    (val : P.DemandPoint → ℝ) :
    P.serviceOutTerm x a val = P.mu ⟨x.loc, hD⟩ * val ⟨x.loc, hD⟩ := by
  classical
  simp [SchedulingNetwork.serviceOutTerm, hD, ha, hq]

lemma SchedulingNetwork.serviceOutTerm_of_ne_loc (P : SchedulingNetwork V) {x : State P} {a : V}
    (ha : a ≠ x.loc) (val : P.DemandPoint → ℝ) :
    P.serviceOutTerm x a val = 0 := by
  classical
  simp [SchedulingNetwork.serviceOutTerm, ha]

lemma SchedulingNetwork.serviceOutTerm_of_queue_zero (P : SchedulingNetwork V) {x : State P}
    (a : V) (hD : x.loc ∈ P.demandPoints) (hq : x.queue ⟨x.loc, hD⟩ = 0)
    (val : P.DemandPoint → ℝ) :
    P.serviceOutTerm x a val = 0 := by
  classical
  simp [SchedulingNetwork.serviceOutTerm, hD, hq]

lemma SchedulingNetwork.serviceOutTerm_of_notMem (P : SchedulingNetwork V) {x : State P} (a : V)
    (hN : x.loc ∉ P.demandPoints) (val : P.DemandPoint → ℝ) :
    P.serviceOutTerm x a val = 0 := by
  classical
  simp [SchedulingNetwork.serviceOutTerm, hN]

/-- Switching rate contribution $\tau \cdot \mathrm{val}$ when $\mathrm{Adj}(v(\mathbf{x}), a)$ and
$0$ otherwise. -/
noncomputable def SchedulingNetwork.switchOutTerm (P : SchedulingNetwork V) (x : State P)
    (a : V) (val : ℝ) : ℝ := by
  classical
  exact if P.graph.Adj x.loc a then P.switchRate * val else 0

lemma SchedulingNetwork.switchOutTerm_of_adj (P : SchedulingNetwork V) {x : State P} {a : V}
    (hadj : P.graph.Adj x.loc a) (val : ℝ) :
    P.switchOutTerm x a val = P.switchRate * val := by
  classical
  simp [SchedulingNetwork.switchOutTerm, hadj]

lemma SchedulingNetwork.switchOutTerm_of_not_adj (P : SchedulingNetwork V) {x : State P} {a : V}
    (hnadj : ¬ P.graph.Adj x.loc a) (val : ℝ) :
    P.switchOutTerm x a val = 0 := by
  classical
  simp [SchedulingNetwork.switchOutTerm, hnadj]

/-- Total outgoing transition rate $q(\mathbf{x}, a)$ from state `x` under action `a`. -/
noncomputable def SchedulingNetwork.totalOutRate (P : SchedulingNetwork V) (x : State P)
    (a : V) : ℝ :=
  P.totalArrivalRate + P.serviceOutTerm x a (fun _ ↦ 1) + P.switchOutTerm x a 1

lemma SchedulingNetwork.totalOutRate_def (P : SchedulingNetwork V) (x : State P) (a : V) :
    P.totalOutRate x a =
      P.totalArrivalRate + P.serviceOutTerm x a (fun _ ↦ 1) + P.switchOutTerm x a 1 := by
  rfl

lemma SchedulingNetwork.totalOutRate_le (P : SchedulingNetwork V) (x : State P) (a : V) :
    P.totalOutRate x a ≤ P.totalArrivalRate + P.maxServiceSwitchRate := by
  classical
  unfold SchedulingNetwork.totalOutRate SchedulingNetwork.serviceOutTerm
    SchedulingNetwork.switchOutTerm
  by_cases hadj : P.graph.Adj x.loc a
  · have hne : a ≠ x.loc := fun h ↦ P.graph.loopless.irrefl x.loc (h ▸ hadj)
    simp [hadj, hne, P.switchRate_le_maxServiceSwitchRate]
  · simp only [hadj, ite_false, add_zero]
    by_cases hD : x.loc ∈ P.demandPoints
    · rw [dite_eq_left hD]
      split_ifs
      · rw [mul_one]
        exact add_le_add_right (P.mu_le_maxServiceSwitchRate ⟨x.loc, hD⟩) _
      · linarith [P.maxServiceSwitchRate_pos]
    · rw [dite_eq_right hD]
      linarith [P.maxServiceSwitchRate_pos]

lemma SchedulingNetwork.sum_offDiagRate_mul_stepSupport (P : SchedulingNetwork V) (x : State P)
    (a : V) (g : State P → ℝ) :
    ∑ y ∈ P.stepSupport x a, P.offDiagRate x a y * g y =
      (∑ i : P.DemandPoint, P.lam i * g (x.incrQueue P i)) +
      P.serviceOutTerm x a (fun i ↦ g (x.decrQueue P i)) +
      P.switchOutTerm x a (g (x.moveTo P a)) := by
  classical
  let S := P.stepSupport x a
  have hinc : ∀ i : P.DemandPoint, x.incrQueue P i ∈ S := fun i ↦ by
    simp [S, SchedulingNetwork.stepSupport]
  have hdec : ∀ i : P.DemandPoint, x.decrQueue P i ∈ S := fun i ↦ by
    simp [S, SchedulingNetwork.stepSupport]
  have hmov : x.moveTo P a ∈ S := by simp [S, SchedulingNetwork.stepSupport]
  change ∑ y ∈ S, P.offDiagRate x a y * g y = _
  unfold SchedulingNetwork.offDiagRate SchedulingNetwork.serviceOutTerm
    SchedulingNetwork.switchOutTerm
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hite : ∀ y ∈ S, (if y = x.incrQueue P i then P.lam i else 0) * g y =
          if y = x.incrQueue P i then P.lam i * g (x.incrQueue P i) else 0 := by
        intro y _
        split_ifs with hy
        · rw [hy]
        · ring
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' S (x.incrQueue P i)]
      exact ite_eq_left (hinc i)
    · by_cases hD : x.loc ∈ P.demandPoints
      · simp only [dite_eq_left hD]
        by_cases hcond : a = x.loc ∧ 0 < x.queue ⟨x.loc, hD⟩
        · rw [ite_eq_left hcond]
          have hsimp : ∀ y ∈ S,
              (if a = x.loc ∧ 0 < x.queue ⟨x.loc, hD⟩ ∧ y = x.decrQueue P ⟨x.loc, hD⟩ then
                P.mu ⟨x.loc, hD⟩ else 0) * g y =
              if y = x.decrQueue P ⟨x.loc, hD⟩ then
                P.mu ⟨x.loc, hD⟩ * g (x.decrQueue P ⟨x.loc, hD⟩) else 0 := by
            intro y _
            simp only [hcond.1, hcond.2, true_and]
            split_ifs with hy
            · rw [hy]
            · ring
          rw [Finset.sum_congr rfl hsimp, Finset.sum_ite_eq' S (x.decrQueue P ⟨x.loc, hD⟩)]
          exact ite_eq_left (hdec ⟨x.loc, hD⟩)
        · rw [ite_eq_right hcond]
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          split_ifs with hy
          · exact absurd ⟨hy.1, hy.2.1⟩ hcond
          · ring
      · simp [dite_eq_right hD]
  · by_cases hadj : P.graph.Adj x.loc a
    · rw [ite_eq_left hadj]
      have hsimp : ∀ y ∈ S,
          (if P.graph.Adj x.loc a ∧ y = x.moveTo P a then P.switchRate else 0) * g y =
          if y = x.moveTo P a then P.switchRate * g (x.moveTo P a) else 0 := by
        intro y _
        simp only [hadj, true_and]
        split_ifs with hy
        · rw [hy]
        · ring
      rw [Finset.sum_congr rfl hsimp, Finset.sum_ite_eq' S (x.moveTo P a)]
      exact ite_eq_left hmov
    · simp [hadj]

lemma SchedulingNetwork.sum_offDiagRate_stepSupport (P : SchedulingNetwork V) (x : State P)
    (a : V) : ∑ y ∈ P.stepSupport x a, P.offDiagRate x a y = P.totalOutRate x a := by
  have h := P.sum_offDiagRate_mul_stepSupport x a (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [h, P.totalOutRate_def, P.totalArrivalRate_def]

/-- Uniformized single-step transition probability $p_{\mathbf{x},\mathbf{y}}(a)$. -/
noncomputable def SchedulingNetwork.stepProb (P : SchedulingNetwork V) (x : State P)
    (a : V) (y : State P) : ℝ := by
  classical
  exact if y = x then 1 - P.totalOutRate x a * P.uniformizationStep
    else P.offDiagRate x a y * P.uniformizationStep

lemma SchedulingNetwork.stepProb_def (P : SchedulingNetwork V) [DecidableEq V] (x : State P)
    (a : V) (y : State P) :
    P.stepProb x a y = if y = x then 1 - P.totalOutRate x a * P.uniformizationStep
      else P.offDiagRate x a y * P.uniformizationStep := by
  unfold SchedulingNetwork.stepProb
  congr

@[simp]
lemma SchedulingNetwork.stepProb_self (P : SchedulingNetwork V) (x : State P) (a : V) :
    P.stepProb x a x = 1 - P.totalOutRate x a * P.uniformizationStep := by
  simp [SchedulingNetwork.stepProb]

lemma SchedulingNetwork.stepProb_of_ne (P : SchedulingNetwork V) {x y : State P} (a : V)
    (h : y ≠ x) : P.stepProb x a y = P.offDiagRate x a y * P.uniformizationStep := by
  simp [SchedulingNetwork.stepProb, h]

lemma SchedulingNetwork.stepProb_nonneg (P : SchedulingNetwork V) (x : State P) (a : V)
    (y : State P) : 0 ≤ P.stepProb x a y := by
  classical
  unfold SchedulingNetwork.stepProb
  split_ifs with h
  · have hle := mul_le_mul_of_nonneg_right (P.totalOutRate_le x a)
      (le_of_lt P.uniformizationStep_pos)
    rw [P.rate_sum_mul_uniformizationStep] at hle
    linarith
  · exact mul_nonneg (P.offDiagRate_nonneg x a y) (le_of_lt P.uniformizationStep_pos)

lemma SchedulingNetwork.stepProb_eq_zero_of_notMem_stepSupport (P : SchedulingNetwork V)
    {x : State P} {a : V} {y : State P} (hy : y ∉ P.stepSupport x a) :
    P.stepProb x a y = 0 := by
  have hne : y ≠ x := fun h ↦ hy (h ▸ P.mem_stepSupport_self x a)
  rw [P.stepProb_of_ne a hne, P.offDiagRate_eq_zero_of_notMem_stepSupport hy, zero_mul]

lemma SchedulingNetwork.sum_stepProb_stepSupport (P : SchedulingNetwork V) (x : State P)
    (a : V) : ∑ y ∈ P.stepSupport x a, P.stepProb x a y = 1 := by
  classical
  rw [← Finset.sum_erase_add _ _ (P.mem_stepSupport_self x a), P.stepProb_self]
  have herase : ∑ y ∈ (P.stepSupport x a).erase x, P.stepProb x a y =
      (∑ y ∈ P.stepSupport x a, P.offDiagRate x a y) * P.uniformizationStep := by
    rw [← Finset.sum_erase_add (P.stepSupport x a) (fun y ↦ P.offDiagRate x a y)
      (P.mem_stepSupport_self x a), P.offDiagRate_self, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    exact P.stepProb_of_ne a (Finset.ne_of_mem_erase hy)
  rw [herase, P.sum_offDiagRate_stepSupport]
  ring

lemma SchedulingNetwork.stepProb_le_one (P : SchedulingNetwork V) (x : State P) (a : V)
    (y : State P) : P.stepProb x a y ≤ 1 := by
  classical
  by_cases hy : y ∈ P.stepSupport x a
  · rw [← P.sum_stepProb_stepSupport x a]
    exact Finset.single_le_sum (fun z _ ↦ P.stepProb_nonneg x a z) hy
  · rw [P.stepProb_eq_zero_of_notMem_stepSupport hy]
    exact zero_le_one

end UniformizedTransitions

end Papers.arxiv_2509_06578

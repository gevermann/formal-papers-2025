module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Guo, Xin Wen, "Nonstationary
   nonzero-sum Markov games under a probability criterion", arXiv:2505.10126,
   https://arxiv.org/abs/2505.10126. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10126.Value

/-!
# Nonstationary Nonzero-Sum Markov Games: Reachability and Finite Hitting

This module formalizes recursive stage reachability from initial states and almost-sure finite
hitting of target set $D$ under Assumption A (on reachable states) and under `AssumptionATraj` (for
all states) from Section 3 of
*Nonstationary nonzero-sum Markov games under a probability criterion* (arXiv:2505.10126) under
standard Lean axioms.

## Main declarations

- `NonstationaryMarkovGame.IsReachableState`,
  `NonstationaryMarkovGame.isReachableState_zero`,
  `NonstationaryMarkovGame.isReachableState_succ`,
  `NonstationaryMarkovGame.isReachableState_of_trans_pos`: recursive stage-$n$ reachability via a
  positive-probability transition chain from stage $0$.
- `NonstationaryMarkovGame.markovStartMeasure_tauD_lt_top_of_isReachableState`,
  `NonstationaryMarkovGame.markovStartMeasure_tauD_lt_top`: almost-sure finite hitting of target
  set $D$ under randomized Markov multipolicies.

## Source correspondence

- `\label{sec3}` (Assumption A, finite hitting of $D$ from stage $n$): `IsReachableState`,
  `markovStartMeasure_tauD_lt_top_of_isReachableState`, `markovStartMeasure_tauD_lt_top`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_10126

namespace NonstationaryMarkovGame

section Reachability

variable {N : ℕ} {State : Type*} {Act : ℕ → Fin N → Type*}
  (G : NonstationaryMarkovGame N State Act)

/-- Recursive reachability of a stage-$n$ state $i \in S_n$ via a positive-probability transition
chain from stage $0$. -/
def IsReachableState : (n : ℕ) → G.S n → Prop
  | 0, _ => True
  | n + 1, j => ∃ i : G.S n, IsReachableState n i ∧ ∃ a : G.JointAction n i,
      0 < G.trans n i a j

/-- Every initial state $i \in S_0$ is reachable at stage $0$. -/
@[simp]
lemma isReachableState_zero (i : G.S 0) : G.IsReachableState 0 i := trivial

/-- Definitional characterization of `IsReachableState` at stage $0$. -/
lemma isReachableState_zero_iff (i : G.S 0) : G.IsReachableState 0 i ↔ True := Iff.rfl

/-- Recursive characterization of `IsReachableState` at stage $n + 1$. -/
lemma isReachableState_succ (n : ℕ) (j : G.S (n + 1)) :
    G.IsReachableState (n + 1) j ↔
      ∃ i : G.S n, G.IsReachableState n i ∧ ∃ a : G.JointAction n i, 0 < G.trans n i a j :=
  Iff.rfl

/-- A one-step positive-probability transition from a reachable state yields a reachable next
state. -/
lemma isReachableState_of_trans_pos {n : ℕ} {i : G.S n} (hi : G.IsReachableState n i)
    (a : G.JointAction n i) {j : G.S (n + 1)} (hpos : 0 < G.trans n i a j) :
    G.IsReachableState (n + 1) j :=
  ⟨i, hi, a, hpos⟩

private def tailFrom (n : ℕ) (ω : G.Path) : (m : ℕ) → G.StagePoint (n + m) := fun m ↦ ω (n + m)

private lemma measurable_tailFrom (n : ℕ) : Measurable (G.tailFrom n) :=
  Measurable.of_eval fun m ↦ measurable_pi_apply (n + m)

private def shiftRestrict (n m : ℕ) (p : (t : Finset.Iic (n + m)) → G.StagePoint t.1) :
    (j : Finset.Iic m) → G.StagePoint (n + j.1) :=
  fun j ↦ p ⟨n + j.1, Finset.mem_Iic.2 (Nat.add_le_add_left (Finset.mem_Iic.1 j.2) n)⟩

private noncomputable def padTailPrefix (n m : ℕ)
    (u : (j : Finset.Iic m) → G.StagePoint (n + j.1)) :
    (t : Finset.Iic (n + m)) → G.StagePoint t.1 :=
  fun t ↦ if ht : t.1 < n then Classical.arbitrary (G.StagePoint t.1)
    else G.castStagePoint (Nat.add_sub_cancel' (not_lt.1 ht))
      (u ⟨t.1 - n, Finset.mem_Iic.2
        (Nat.sub_le_of_le_add ((Finset.mem_Iic.1 t.2).trans_eq (Nat.add_comm n m)))⟩)

private def extendTailStep (n m : ℕ) (u : (j : Finset.Iic m) → G.StagePoint (n + j.1))
    (q : G.StagePoint (n + m + 1)) : (j : Finset.Iic (m + 1)) → G.StagePoint (n + j.1) :=
  fun j ↦ if hj : j.1 < m + 1 then u ⟨j.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 hj)⟩
    else G.castStagePoint (by
      have hjm := (le_antisymm (Finset.mem_Iic.1 j.2) (not_lt.1 hj)).symm; omega) q

private lemma castStagePoint_heq {a b : ℕ} (h : a = b) (p : G.StagePoint a) :
    HEq (G.castStagePoint h p) p := by cases h; rfl

private lemma stepPMF_markov_agree (φ₁ φ₂ : G.MarkovMultipolicy) {t : ℕ}
    (hagree : ∀ l, φ₁ l (t + 1) = φ₂ l (t + 1))
    (x y : (m : Finset.Iic t) → G.StagePoint m.1)
    (hxy : x ⟨t, Finset.mem_Iic.2 le_rfl⟩ = y ⟨t, Finset.mem_Iic.2 le_rfl⟩) :
    G.stepPMF (G.markovToMultipolicy φ₁) t x = G.stepPMF (G.markovToMultipolicy φ₂) t y := by
  ext q; rw [G.stepPMF_apply, G.stepPMF_apply]
  simp only [markovToMultipolicy_apply, markovToPolicy_apply]; simp_rw [hagree]
  exact congrArg (fun s : G.StagePoint t ↦
    if q.goal = s.goal - G.rewardVec t s.state s.action then
      G.trans t s.state s.action q.state * ∏ k : Fin N, φ₂ k (t + 1) q.state q.goal (q.action k)
    else 0) hxy

private lemma padTailPrefix_shiftRestrict_last (n m : ℕ)
    (a : (t : Finset.Iic (n + m)) → G.StagePoint t.1) :
    G.padTailPrefix n m (G.shiftRestrict n m a) ⟨n + m, Finset.mem_Iic.2 le_rfl⟩ =
      a ⟨n + m, Finset.mem_Iic.2 le_rfl⟩ := by
  apply eq_of_heq; rw [padTailPrefix, dite_eq_right (Nat.not_lt.2 (Nat.le_add_right n m))]
  refine (G.castStagePoint_heq _ _).trans ?_
  dsimp only [shiftRestrict]
  have harg : ∀ {t₁ t₂ : Finset.Iic (n + m)}, t₁ = t₂ → HEq (a t₁) (a t₂) := by
    rintro t _ rfl; rfl
  exact harg (Subtype.ext (by simp))

/-- One-step decomposition of `Kernel.partialTraj` at step `n` as a pushforward of `stepKernel`. -/
lemma partialTraj_succ_self_eq_map [Countable State] (π : G.Multipolicy) (n : ℕ)
    (x : (m : Finset.Iic n) → G.StagePoint m.1) :
    Kernel.partialTraj (G.stepKernel π) n (n + 1) x =
      (G.stepKernel π n x).map
        (fun q ↦ IicProdIoc n (n + 1) (x, MeasurableEquiv.piSingleton n q)) := by
  rw [Kernel.partialTraj_succ_self, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.id_apply, Kernel.map_apply _ (by fun_prop), Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Composition identity for `Kernel.partialTraj` from `n` to `n + m + 1`. -/
lemma partialTraj_add_succ [Countable State] (π : G.Multipolicy) (n m : ℕ) :
    Kernel.partialTraj (G.stepKernel π) n (n + (m + 1)) =
      (Kernel.partialTraj (G.stepKernel π) (n + m) (n + m + 1)).comp
        (Kernel.partialTraj (G.stepKernel π) n (n + m)) :=
  (Kernel.partialTraj_comp_partialTraj (κ := G.stepKernel π) (Nat.le_add_right n m)
    (Nat.le_succ (n + m))).symm

private lemma map_partialTraj_shiftRestrict_of_agree [Countable State]
    (φ₁ φ₂ : G.MarkovMultipolicy) (n : ℕ) (hagree : ∀ t ≥ n + 1, ∀ l, φ₁ l t = φ₂ l t)
    (m : ℕ) (x y : (t : Finset.Iic n) → G.StagePoint t.1)
    (hxy : x ⟨n, Finset.mem_Iic.2 le_rfl⟩ = y ⟨n, Finset.mem_Iic.2 le_rfl⟩) :
    (Kernel.partialTraj (G.stepKernel (G.markovToMultipolicy φ₁)) n (n + m) x).map
        (G.shiftRestrict n m) =
      (Kernel.partialTraj (G.stepKernel (G.markovToMultipolicy φ₂)) n (n + m) y).map
        (G.shiftRestrict n m) := by
  let κ₁ := G.stepKernel (G.markovToMultipolicy φ₁)
  let κ₂ := G.stepKernel (G.markovToMultipolicy φ₂)
  induction m with
  | zero =>
    change (Kernel.partialTraj κ₁ n n x).map (G.shiftRestrict n 0) =
      (Kernel.partialTraj κ₂ n n y).map (G.shiftRestrict n 0)
    simp only [Kernel.partialTraj_self, Kernel.id_apply,
      Measure.map_dirac' (Measurable.of_discrete)]
    congr 1; funext ⟨j, hj⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.1 hj); exact hxy
  | succ m ih =>
    have hsucc : ∀ (φ : G.MarkovMultipolicy) (z : (t : Finset.Iic n) → G.StagePoint t.1),
        (Kernel.partialTraj (G.stepKernel (G.markovToMultipolicy φ)) n (n + (m + 1)) z).map
            (G.shiftRestrict n (m + 1)) =
          ((Kernel.partialTraj (G.stepKernel (G.markovToMultipolicy φ)) n (n + m) z).map
              (G.shiftRestrict n m)).bind fun u ↦
            (G.stepKernel (G.markovToMultipolicy φ) (n + m) (G.padTailPrefix n m u)).map
              (G.extendTailStep n m u) := by
      intro φ z; let κ := G.stepKernel (G.markovToMultipolicy φ)
      rw [G.partialTraj_add_succ (G.markovToMultipolicy φ) n m, Kernel.comp_apply,
        Measure.map_bind (Kernel.partialTraj κ (n + m) (n + m + 1)).aemeasurable
          (Measurable.of_discrete).aemeasurable]
      have hbind : (fun a : (t : Finset.Iic (n + m)) → G.StagePoint t.1 ↦
          (Kernel.partialTraj κ (n + m) (n + m + 1) a).map (G.shiftRestrict n (m + 1))) =
          (fun u ↦ (κ (n + m) (G.padTailPrefix n m u)).map (G.extendTailStep n m u)) ∘
            G.shiftRestrict n m := by
        funext a
        have hk_eq : κ (n + m) a = κ (n + m) (G.padTailPrefix n m (G.shiftRestrict n m a)) := by
          simp only [κ, stepKernel_apply]
          exact congrArg PMF.toMeasure (G.stepPMF_markov_agree φ φ (fun _ ↦ rfl) _ _
            (G.padTailPrefix_shiftRestrict_last n m a).symm)
        rw [G.partialTraj_succ_self_eq_map _ (n + m) a,
          Measure.map_map (Measurable.of_discrete) (Measurable.of_discrete), hk_eq]
        congr 1; funext q ⟨j, hj⟩
        simp only [Function.comp_apply, shiftRestrict, extendTailStep, IicProdIoc_def]
        by_cases hjm : j < m + 1
        · simp [hjm, show n + j ≤ n + m by omega]
        · obtain rfl : m + 1 = j := by have := Finset.mem_Iic.1 hj; omega
          apply eq_of_heq
          simp only [show ¬ n + (m + 1) ≤ n + m by omega, ↓reduceDIte,
            MeasurableEquiv.piSingleton, show ¬ m + 1 < m + 1 by omega]
          exact (cast_heq (by rw [Nat.add_assoc]) q).trans (G.castStagePoint_heq _ q).symm
      rw [hbind]; symm
      exact Measure.bind_map (Measurable.of_discrete).aemeasurable
        (Measurable.of_discrete).aemeasurable
    have hk_eq : (fun u ↦ (κ₁ (n + m) (G.padTailPrefix n m u)).map (G.extendTailStep n m u)) =
        (fun u ↦ (κ₂ (n + m) (G.padTailPrefix n m u)).map (G.extendTailStep n m u)) := by
      funext u; congr 1; simp only [κ₁, κ₂, stepKernel_apply]
      exact congrArg PMF.toMeasure (G.stepPMF_markov_agree φ₁ φ₂
        (hagree (n + m + 1) (by omega)) _ _ rfl)
    rw [hsucc φ₁ x, hsucc φ₂ y, hk_eq, ih]

/-- Two finite measures on a sequence space `ℕ → α t` whose `frestrictLe m` marginals agree for
all `m : ℕ` are equal. -/
lemma isProjective_eq_of_frestrictLe {α : ℕ → Type*} [∀ t, MeasurableSpace (α t)]
    (ν₁ ν₂ : Measure ((t : ℕ) → α t)) [IsFiniteMeasure ν₁]
    (hmarg : ∀ m : ℕ, ν₁.map (Preorder.frestrictLe m) = ν₂.map (Preorder.frestrictLe m)) :
    ν₁ = ν₂ := by
  let μfam : (m : ℕ) → Measure ((j : Finset.Iic m) → α j.1) :=
    fun m ↦ ν₁.map (Preorder.frestrictLe m)
  have _ : ∀ m : ℕ, IsFiniteMeasure (μfam m) := fun m ↦ by dsimp only [μfam]; infer_instance
  let P := MeasureTheory.inducedFamily (X := α) μfam
  have hfam : ∀ a b : ℕ, ∀ hab : a ≤ b, (μfam b).map (Preorder.frestrictLe₂ hab) = μfam a :=
    fun a b hab ↦ by
      change (ν₁.map (Preorder.frestrictLe b)).map (Preorder.frestrictLe₂ hab) =
        ν₁.map (Preorder.frestrictLe a)
      rw [Measure.map_map (Preorder.measurable_frestrictLe₂ hab)
          (Preorder.measurable_frestrictLe b), Preorder.frestrictLe₂_comp_frestrictLe]
  have hP : MeasureTheory.IsProjectiveMeasureFamily P :=
    MeasureTheory.isProjectiveMeasureFamily_inducedFamily μfam hfam
  have _ : ∀ I : Finset ℕ, IsFiniteMeasure (P I) := fun I ↦ by
    dsimp only [P, MeasureTheory.inducedFamily]; infer_instance
  have hlim₁ := (MeasureTheory.isProjectiveLimit_nat_iff hP ν₁).mpr fun m ↦ by
    dsimp only [P]; rw [MeasureTheory.inducedFamily_Iic]
  have hlim₂ := (MeasureTheory.isProjectiveLimit_nat_iff hP ν₂).mpr fun m ↦ by
    dsimp only [P]; rw [MeasureTheory.inducedFamily_Iic]; exact (hmarg m).symm
  exact hlim₁.unique hlim₂

private lemma map_traj_tailFrom_eq_of_agree [Countable State] (φ₁ φ₂ : G.MarkovMultipolicy)
    (n : ℕ) (hagree : ∀ t ≥ n + 1, ∀ l, φ₁ l t = φ₂ l t)
    (x y : (t : Finset.Iic n) → G.StagePoint t.1)
    (hxy : x ⟨n, Finset.mem_Iic.2 le_rfl⟩ = y ⟨n, Finset.mem_Iic.2 le_rfl⟩) :
    (Kernel.traj (G.stepKernel (G.markovToMultipolicy φ₁)) n x).map (G.tailFrom n) =
      (Kernel.traj (G.stepKernel (G.markovToMultipolicy φ₂)) n y).map (G.tailFrom n) := by
  refine isProjective_eq_of_frestrictLe _ _ fun m ↦ ?_
  have hcomp : ∀ (κ : ∀ t, Kernel ((s : Finset.Iic t) → G.StagePoint s.1) (G.StagePoint (t + 1)))
      [∀ t, IsMarkovKernel (κ t)] (z : (t : Finset.Iic n) → G.StagePoint t.1),
      ((Kernel.traj κ n z).map (G.tailFrom n)).map (Preorder.frestrictLe m) =
        (Kernel.partialTraj κ n (n + m) z).map (G.shiftRestrict n m) := fun κ _ z ↦ by
    rw [Measure.map_map (Preorder.measurable_frestrictLe m) (G.measurable_tailFrom n)]
    have hfac : Preorder.frestrictLe m ∘ G.tailFrom n =
        G.shiftRestrict n m ∘ Preorder.frestrictLe (n + m) := rfl
    rw [hfac, ← Measure.map_map (Measurable.of_discrete) (Preorder.measurable_frestrictLe (n + m)),
      ← Kernel.map_apply _ (Preorder.measurable_frestrictLe (n + m)), Kernel.traj_map_frestrictLe]
  rw [hcomp _ x, hcomp _ y]
  exact G.map_partialTraj_shiftRestrict_of_agree φ₁ φ₂ n hagree m x y hxy

private noncomputable def padTailPath (n : ℕ) (ψ : (m : ℕ) → G.StagePoint (n + m)) : G.Path :=
  fun t ↦ if ht : t < n then Classical.arbitrary (G.StagePoint t)
    else G.castStagePoint (Nat.add_sub_cancel' (not_lt.1 ht)) (ψ (t - n))

private lemma measurable_padTailPath (n : ℕ) : Measurable (G.padTailPath n) := by
  refine Measurable.of_eval fun t ↦ ?_
  by_cases ht : t < n
  · simp [padTailPath, ht, measurable_const]
  · simp only [padTailPath, ht, ↓reduceDIte]
    exact (Measurable.of_discrete (f := fun p : G.StagePoint (n + (t - n)) ↦
      G.castStagePoint (Nat.add_sub_cancel' (not_lt.1 ht)) p)).comp (measurable_pi_apply (t - n))

private lemma padTailPath_tailFrom_ge (n : ℕ) (ω : G.Path) {t : ℕ} (ht : n ≤ t) :
    G.padTailPath n (G.tailFrom n ω) t = ω t := by
  rw [padTailPath, dite_eq_right (not_lt.2 ht), tailFrom, castStagePoint_apply]

private lemma tauD_lt_top_eq_preimage_tailFrom (n : ℕ) :
    ∃ E' : Set ((m : ℕ) → G.StagePoint (n + m)),
      MeasurableSet E' ∧ {ω : G.Path | G.tauD n ω < ⊤} = G.tailFrom n ⁻¹' E' := by
  refine ⟨G.padTailPath n ⁻¹' {ω : G.Path | G.tauD n ω < ⊤},
    (G.measurableSet_tauD_lt_top n).preimage (G.measurable_padTailPath n), ?_⟩
  ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, G.tauD_lt_top_iff]
  exact ⟨fun ⟨m, hnm, hm⟩ ↦ ⟨m, hnm, by rw [G.padTailPath_tailFrom_ge n ω hnm]; exact hm⟩,
    fun ⟨m, hnm, hm⟩ ↦ ⟨m, hnm, by rw [← G.padTailPath_tailFrom_ge n ω hnm]; exact hm⟩⟩

/-- Under a randomized Markov multipolicy, the trajectory probability of `goalReachedEvent k n lam`
depends on the prefix up to stage `n` only through its stage-`n` point. -/
lemma traj_goalReachedEvent_eq_of_last_eq [Countable State] (k : Fin N) (n : ℕ) (lam : Fin N → ℚ)
    (φ : G.MarkovMultipolicy) {x y : (m : Finset.Iic n) → G.StagePoint m.1}
    (hxy : x ⟨n, Finset.mem_Iic.2 le_rfl⟩ = y ⟨n, Finset.mem_Iic.2 le_rfl⟩) :
    Kernel.traj (G.stepKernel (G.markovToMultipolicy φ)) n x (G.goalReachedEvent k n lam) =
      Kernel.traj (G.stepKernel (G.markovToMultipolicy φ)) n y (G.goalReachedEvent k n lam) := by
  let E' := G.padTailPath n ⁻¹' G.goalReachedEvent k n lam
  have hmE' : MeasurableSet E' :=
    (G.measurableSet_goalReachedEvent k n lam).preimage (G.measurable_padTailPath n)
  have hE' : G.goalReachedEvent k n lam = G.tailFrom n ⁻¹' E' := by
    ext ω
    have htau : G.tauD n ω = G.tauD n (G.padTailPath n (G.tailFrom n ω)) := by
      rw [G.tauD_def, G.tauD_def]; congr 1; ext c
      exact ⟨fun ⟨m, hm, hnm, hD⟩ ↦ ⟨m, hm, hnm, by rwa [G.padTailPath_tailFrom_ge n ω hnm]⟩,
        fun ⟨m, hm, hnm, hD⟩ ↦ ⟨m, hm, hnm, by rwa [← G.padTailPath_tailFrom_ge n ω hnm]⟩⟩
    have hrew : G.cumRewardENNReal k n ω =
        G.cumRewardENNReal k n (G.padTailPath n (G.tailFrom n ω)) := by
      rw [G.cumRewardENNReal_def, G.cumRewardENNReal_def, htau]
      refine tsum_congr fun t ↦ ?_
      by_cases hnt : (n : ℕ∞) ≤ t
      · rw [G.padTailPath_tailFrom_ge n ω (Nat.cast_le.1 hnt)]
      · simp [hnt]
    simp only [Set.mem_preimage, E', G.mem_goalReachedEvent_iff, hrew]
  have h1 : ∀ z, Kernel.traj (G.stepKernel (G.markovToMultipolicy φ)) n z
        (G.goalReachedEvent k n lam) =
      ((Kernel.traj (G.stepKernel (G.markovToMultipolicy φ)) n z).map (G.tailFrom n)) E' :=
    fun z ↦ by rw [hE', Measure.map_apply (G.measurable_tailFrom n) hmE']
  rw [h1 x, h1 y, G.map_traj_tailFrom_eq_of_agree φ φ n (fun _ _ _ ↦ rfl) x y hxy]

private lemma trajMeasure_historyRV_eq_of_lt [Countable State]
    (γ : PMF (G.S 0 × (Fin N → ℚ))) (π₁ π₂ : G.Multipolicy) :
    ∀ (n : ℕ), (∀ t < n, ∀ l, π₁ l t = π₂ l t) → ∀ (h : G.History n),
      G.trajMeasure γ π₁ {ω | G.historyRV n ω = h} =
        G.trajMeasure γ π₂ {ω | G.historyRV n ω = h}
  | 0, _, h => by rw [G.trajMeasure_historyRV_zero, G.trajMeasure_historyRV_zero]
  | n + 1, hagree, h => by
    rw [G.trajMeasure_historyRV_succ, G.trajMeasure_historyRV_succ,
      G.trajMeasure_historyRV_and_action_eq, G.trajMeasure_historyRV_and_action_eq,
      trajMeasure_historyRV_eq_of_lt γ π₁ π₂ n (fun t ht l ↦ hagree t (Nat.lt_succ_of_lt ht) l)
        h.init]
    have hprod : (∏ k : Fin N, π₁ k n h.init (h.lastAction k)) =
        ∏ k : Fin N, π₂ k n h.init (h.lastAction k) :=
      Finset.prod_congr rfl fun l _ ↦ by rw [hagree n (Nat.lt_succ_self n) l]
    rw [hprod]

/-- The last action vector of `hn.snoc a j lam` is heterogeneously equal to `a`. -/
lemma history_lastAction_snoc {n : ℕ} (hn : G.History n)
    (a : G.JointAction n hn.curState) (j : G.S (n + 1)) (lam : Fin N → ℚ) :
    HEq (hn.snoc a j lam).lastAction a := by
  change HEq ((Fin.snoc (α := fun m : Fin (n + 1) ↦ G.StagePoint m.1)
    hn.past ⟨hn.curState, hn.curGoal, a⟩ (Fin.last n)).action) a
  rw [Fin.snoc_last]

private lemma snoc_traj_congr [Countable State] (γ : PMF (G.S 0 × (Fin N → ℚ)))
    (π : G.Multipolicy) {n : ℕ} {h₁ h₂ : G.History n} (hh : h₁ = h₂)
    {a₁ : G.JointAction n h₁.curState} {a₂ : G.JointAction n h₂.curState} (ha : HEq a₁ a₂)
    (j : G.S (n + 1)) (lam : Fin N → ℚ) :
    G.trajMeasure γ π {ω | G.historyRV n ω = h₁} * (∏ k : Fin N, π k n h₁ (a₁ k)) *
        (if lam = h₁.curGoal - G.rewardVec n h₁.curState a₁
          then G.trans n h₁.curState a₁ j else 0) =
      G.trajMeasure γ π {ω | G.historyRV n ω = h₂} * (∏ k : Fin N, π k n h₂ (a₂ k)) *
        (if lam = h₂.curGoal - G.rewardVec n h₂.curState a₂
          then G.trans n h₂.curState a₂ j else 0) := by
  subst hh; cases eq_of_heq ha; rfl

/-- Exact probability of observing the extended history `hn.snoc a j lam` at stage `n + 1`. -/
lemma trajMeasure_historyRV_snoc [Countable State] (γ : PMF (G.S 0 × (Fin N → ℚ)))
    (π : G.Multipolicy) {n : ℕ} (hn : G.History n) (a : G.JointAction n hn.curState)
    (j : G.S (n + 1)) (lam : Fin N → ℚ) :
    G.trajMeasure γ π {ω | G.historyRV (n + 1) ω = hn.snoc a j lam} =
      G.trajMeasure γ π {ω | G.historyRV n ω = hn} * (∏ k : Fin N, π k n hn (a k)) *
        (if lam = hn.curGoal - G.rewardVec n hn.curState a
          then G.trans n hn.curState a j else 0) := by
  rw [G.trajMeasure_historyRV_succ, G.trajMeasure_historyRV_and_action_eq]
  exact G.snoc_traj_congr γ π (History.init_snoc hn a j lam)
    (G.history_lastAction_snoc hn a j lam) j lam

private noncomputable def overrideAction {n t : ℕ} (i : G.S n) (a : G.JointAction n i)
    (φ : G.MarkovMultipolicy) (l : Fin N) (s : G.S t) (g : Fin N → ℚ) : PMF (G.avail t l s) :=
  if ht : t = n then
    by classical subst ht; exact if hs : s = i then PMF.pure (hs ▸ a l) else φ l t s g
  else φ l t s g

private lemma overrideAction_ne {n t : ℕ} (ht : t ≠ n) (i : G.S n) (a : G.JointAction n i)
    (φ : G.MarkovMultipolicy) (l : Fin N) (s : G.S t) (g : Fin N → ℚ) :
    G.overrideAction i a φ l s g = φ l t s g := by rw [overrideAction, dite_eq_right ht]

private lemma overrideAction_self {n : ℕ} (i : G.S n) (a : G.JointAction n i)
    (φ : G.MarkovMultipolicy) (l : Fin N) (g : Fin N → ℚ) :
    G.overrideAction i a φ l i g = PMF.pure (a l) := by
  classical
  rw [overrideAction, dite_eq_left rfl]; simp

private lemma exists_reachable_witness [Countable State] :
    ∀ (n : ℕ) (i : G.S n), G.IsReachableState n i → ∀ (lam : Fin N → ℚ) (φ : G.MarkovMultipolicy),
      ∃ (i₀ : G.S 0) (lam₀ : Fin N → ℚ) (h : G.History n) (φ' : G.MarkovMultipolicy),
        h.curState = i ∧ h.curGoal = lam ∧ (∀ t ≥ n, ∀ l, φ' l t = φ l t) ∧
          0 < G.diracTrajMeasure i₀ lam₀ (G.markovToMultipolicy φ') {ω | G.historyRV n ω = h}
  | 0, i, _, lam, φ => by
    refine ⟨i, lam, History.zero G i lam, φ, rfl, rfl, fun _ _ _ ↦ rfl, ?_⟩
    rw [G.diracTrajMeasure_def, G.trajMeasure_historyRV_zero, History.zero_curState,
      History.zero_curGoal, PMF.pure_apply, ite_eq_left rfl]; exact zero_lt_one
  | n + 1, j, hreach, lam, φ => by
    classical
    obtain ⟨i, hi_reach, a, htrans⟩ := (G.isReachableState_succ n j).1 hreach
    obtain ⟨i₀, lam₀, hn, φprev, hns, hng, _, hpos_prev⟩ :=
      exists_reachable_witness n i hi_reach (lam + G.rewardVec n i a) φ
    let φ' : G.MarkovMultipolicy := fun l t s g ↦
      if t < n then φprev l t s g else G.overrideAction i a φ l s g
    have hlt_agree : ∀ t < n, ∀ l,
        (G.markovToMultipolicy φ') l t = (G.markovToMultipolicy φprev) l t := fun t ht l ↦ by
      funext h'; simp only [markovToMultipolicy_apply, markovToPolicy_apply, φ', ite_eq_left ht]
    have hge_agree : ∀ t ≥ n + 1, ∀ l, φ' l t = φ l t := fun t ht l ↦ by
      funext s g; dsimp only [φ']
      rw [ite_eq_right (Nat.not_lt.2 (Nat.le_of_succ_le ht)),
        G.overrideAction_ne (Nat.ne_of_gt (Nat.lt_of_succ_le ht))]
    let a' : G.JointAction n hn.curState := hns ▸ a
    refine ⟨i₀, lam₀, hn.snoc a' j lam, φ', rfl, rfl, hge_agree, ?_⟩
    have hprev' : 0 < G.diracTrajMeasure i₀ lam₀ (G.markovToMultipolicy φ')
        {ω | G.historyRV n ω = hn} := by
      rw [G.diracTrajMeasure_def, G.trajMeasure_historyRV_eq_of_lt _ _ _ n hlt_agree hn,
        ← G.diracTrajMeasure_def]; exact hpos_prev
    have hact : ∀ l : Fin N, (G.markovToMultipolicy φ') l n hn (a' l) = 1 := fun l ↦ by
      simp only [markovToMultipolicy_apply, markovToPolicy_apply, φ', ite_eq_right (lt_irrefl n)]
      subst hns; rw [G.overrideAction_self]; exact PMF.pure_apply_self _
    have hgoal_eq : lam = hn.curGoal - G.rewardVec n hn.curState a' := by
      subst hns; ext l; simp [hng, a']
    have htrans' : 0 < G.trans n hn.curState a' j := by subst hns; exact htrans
    rw [G.diracTrajMeasure_def, G.trajMeasure_historyRV_snoc, ite_eq_left hgoal_eq,
      ← G.diracTrajMeasure_def, Finset.prod_eq_one fun l _ ↦ hact l, mul_one]
    exact ENNReal.mul_pos hprev'.ne' htrans'.ne'

/-- Expansion of `markovStartMeasure n i lam φ E` by conditioning on the stage-`n` action
distribution. -/
lemma markovStartMeasure_apply_eq [Countable State] (n : ℕ) (i : G.S n)
    (lam : Fin N → ℚ) (φ : G.MarkovMultipolicy) {E : Set G.Path} (hmE : MeasurableSet E) :
    G.markovStartMeasure n i lam φ E =
      ∑ a : G.JointAction n i, (∏ l : Fin N, φ l n i lam (a l)) *
        Kernel.traj (G.stepKernel (G.markovToMultipolicy φ)) n (G.defaultPrefix n i lam a) E := by
  rw [G.markovStartMeasure_def, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
    Measure.bind_apply hmE (Kernel.traj _ n).aemeasurable,
    lintegral_map (Kernel.measurable_coe _ hmE) Measurable.of_discrete, lintegral_fintype]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      ProbabilityTheory.prodPMF_apply, mul_comm]

/-- Under Assumption A, from any reachable state $i \in S_n \setminus D$, target set $D$ is reached
in finite time with probability $1$ under any randomized Markov multipolicy. -/
theorem markovStartMeasure_tauD_lt_top_of_isReachableState [Countable State]
    (hA : G.AssumptionA) (n : ℕ) {i : G.S n} (hreach : G.IsReachableState n i)
    (hi : i.1 ∉ G.D) (lam : Fin N → ℚ) (φ : G.MarkovMultipolicy) :
    G.markovStartMeasure n i lam φ {ω | G.tauD n ω < ⊤} = 1 := by
  classical
  obtain ⟨i₀, lam₀, h, φ', hstate, hgoal, hagree, hpos⟩ :=
    G.exists_reachable_witness n i hreach lam φ
  let π' := G.markovToMultipolicy φ'; let μ := G.diracTrajMeasure i₀ lam₀ π'
  have hprob_pos : 0 < G.historyProb (PMF.pure (i₀, lam₀)) π' n h := by
    rw [G.historyProb_def, Measure.real, ← G.diracTrajMeasure_def]
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hcond1 : condProb μ {ω | G.tauD n ω < ⊤} {ω | G.historyRV n ω = h} = 1 :=
    (G.assumptionA_def).1 hA (PMF.pure (i₀, lam₀)) π' n h (hstate ▸ hi) hprob_pos
  have hinter_eq : μ ({ω | G.tauD n ω < ⊤} ∩ {ω | G.historyRV n ω = h}) =
      μ {ω | G.historyRV n ω = h} := by
    rw [condProb_def, Measure.real, Measure.real, div_eq_one_iff_eq
        (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)).ne'] at hcond1
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hcond1
  have hmT : MeasurableSet {ω : G.Path | G.tauD n ω < ⊤} := G.measurableSet_tauD_lt_top n
  have hdisj' : Pairwise fun a b : G.JointAction n h.curState ↦
      Disjoint ({ω : G.Path | G.tauD n ω < ⊤} ∩
          {ω : G.Path | Preorder.frestrictLe n ω = G.historyActionToPrefix h a})
        ({ω : G.Path | G.tauD n ω < ⊤} ∩
          {ω : G.Path | Preorder.frestrictLe n ω = G.historyActionToPrefix h b}) :=
    fun _ _ hab ↦ (G.pairwise_disjoint_historyActionPrefix h hab).mono
      Set.inter_subset_right Set.inter_subset_right
  obtain ⟨E', hmE', hE'⟩ := G.tauD_lt_top_eq_preimage_tailFrom n
  have htraj_eq : ∀ a : G.JointAction n i,
      Kernel.traj (G.stepKernel π') n (G.historyActionToPrefix h (hstate.symm ▸ a))
          {ω | G.tauD n ω < ⊤} =
        Kernel.traj (G.stepKernel (G.markovToMultipolicy φ)) n (G.defaultPrefix n i lam a)
          {ω | G.tauD n ω < ⊤} := fun a ↦ by
    have h1 : ∀ z : (m : Finset.Iic n) → G.StagePoint m.1, ∀ ψ : G.MarkovMultipolicy,
        Kernel.traj (G.stepKernel (G.markovToMultipolicy ψ)) n z {ω | G.tauD n ω < ⊤} =
          ((Kernel.traj (G.stepKernel (G.markovToMultipolicy ψ)) n z).map (G.tailFrom n)) E' :=
      fun z ψ ↦ by rw [hE', Measure.map_apply (G.measurable_tailFrom n) hmE']
    have hlast : G.historyActionToPrefix h (hstate.symm ▸ a) ⟨n, Finset.mem_Iic.2 le_rfl⟩ =
        G.defaultPrefix n i lam a ⟨n, Finset.mem_Iic.2 le_rfl⟩ := by
      rw [G.historyActionToPrefix_apply_last, G.defaultPrefix_apply_last]
      subst hstate; subst hgoal; rfl
    rw [h1 _ φ', h1 _ φ,
      G.map_traj_tailFrom_eq_of_agree φ' φ n (fun t ht l ↦ hagree t (by omega) l) _ _ hlast]
  let heqv : G.JointAction n i ≃ G.JointAction n h.curState :=
    { toFun := fun a ↦ hstate.symm ▸ a, invFun := fun a ↦ hstate ▸ a,
      left_inv := fun a ↦ by subst hstate; rfl, right_inv := fun a ↦ by subst hstate; rfl }
  have hπ'_eq : ∀ a : G.JointAction n i,
      (∏ l : Fin N, π' l n h ((hstate.symm ▸ a) l)) = ∏ l : Fin N, φ l n i lam (a l) := fun a ↦
    Finset.prod_congr rfl fun l _ ↦ by
      simp only [π', markovToMultipolicy_apply, markovToPolicy_apply, hagree n le_rfl l]
      subst hstate; subst hgoal; rfl
  have hlhs : μ ({ω | G.tauD n ω < ⊤} ∩ {ω | G.historyRV n ω = h}) =
      μ {ω | G.historyRV n ω = h} * G.markovStartMeasure n i lam φ {ω | G.tauD n ω < ⊤} := by
    conv_lhs =>
      rw [G.historyRV_eq_iUnion_prefix h, Set.inter_iUnion,
        measure_iUnion hdisj' fun _ ↦ hmT.inter ((Preorder.measurable_frestrictLe n)
          (MeasurableSet.singleton _)), ← heqv.tsum_eq, tsum_fintype]
    rw [G.markovStartMeasure_apply_eq n i lam φ hmT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change G.diracTrajMeasure i₀ lam₀ π' ({ω | G.tauD n ω < ⊤} ∩
        {ω | Preorder.frestrictLe n ω = G.historyActionToPrefix h (heqv a)}) = _
    have hheqv : heqv a = hstate.symm ▸ a := rfl
    rw [G.diracTrajMeasure_def, G.trajMeasure_inter_prefix_eq _ π' n hmT,
      G.trajMeasure_historyRV_and_action_eq _ π' n h (heqv a), ← G.diracTrajMeasure_def, hheqv]
    change μ {ω | G.historyRV n ω = h} * (∏ l : Fin N, π' l n h ((hstate.symm ▸ a) l)) *
        Kernel.traj (G.stepKernel π') n (G.historyActionToPrefix h (hstate.symm ▸ a))
          {ω | G.tauD n ω < ⊤} = _
    rw [hπ'_eq a, htraj_eq a, mul_assoc]
  rw [hlhs] at hinter_eq
  exact (ENNReal.mul_right_inj hpos.ne' (measure_ne_top μ _)).1
    (hinter_eq.trans (mul_one _).symm)

/-- Under the prefix-level hitting condition `AssumptionATraj`, target set $D$ is reached in
finite time with probability $1$ from every state $i \in S_n \setminus D$ under any randomized
Markov multipolicy. -/
theorem markovStartMeasure_tauD_lt_top [Countable State] (hAT : G.AssumptionATraj) (n : ℕ)
    {i : G.S n} (hi : i.1 ∉ G.D) (lam : Fin N → ℚ) (φ : G.MarkovMultipolicy) :
    G.markovStartMeasure n i lam φ {ω | G.tauD n ω < ⊤} = 1 := by
  have hmT : MeasurableSet {ω : G.Path | G.tauD n ω < ⊤} := G.measurableSet_tauD_lt_top n
  rw [G.markovStartMeasure_apply_eq n i lam φ hmT]
  have hterm : ∀ a : G.JointAction n i, (∏ l : Fin N, φ l n i lam (a l)) *
      Kernel.traj (G.stepKernel (G.markovToMultipolicy φ)) n (G.defaultPrefix n i lam a)
        {ω | G.tauD n ω < ⊤} = ∏ l : Fin N, φ l n i lam (a l) := fun a ↦ by
    rw [(G.assumptionATraj_def).1 hAT n (G.markovToMultipolicy φ) (G.defaultPrefix n i lam a)
      (by rw [G.defaultPrefix_apply_last]; exact hi), mul_one]
  simp_rw [hterm]; exact G.sum_prodPMF_eq_one fun l ↦ φ l n i lam

end Reachability

end NonstationaryMarkovGame

end Papers.arxiv_2505_10126

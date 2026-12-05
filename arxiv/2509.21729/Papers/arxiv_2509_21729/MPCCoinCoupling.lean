module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, Mahdi
   Qaempanah, Mohammad Amin Raeisi, "New Parallel and Streaming Algorithms for Directed Densest
   Subgraph", arXiv:2509.21729, https://arxiv.org/abs/2509.21729. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21729.MPCBinarySearch
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Data-Independent Coin Distributions and Coupling to Algorithm 2

Constructs the data-independent product-Bernoulli coin distributions for the sublinear MPC
binary-search protocol (`bsAllCoinsPMF`) and proves:

* `fullCoinPMF_map_restrict_eq_edgeSamplePMF`: restricting full-pair Bernoulli coins to any edge
  set `E` yields `edgeSamplePMF E p`.
* `algMPCStepDet_congr_nonFrozenEdges` & `phaseCoinsPMF_map_eq_algMPCWithAlpha`: pushing
  `phaseCoinsPMF` through deterministic `algMPCPhaseDet` equals `algMPCWithAlpha`.
* `iterPhasesGridCoinsPMF_map_eq_algMPCIterPhases`: `R_ph`-phase pushforward equals
  `algMPCIterPhases`.
* `phaseGoodMaxDeg_bad_prob_le`: per-phase `PhaseGoodMaxDeg` failure probability is `≤ t / n⁵`.
* `bsStepGood_fail_prob_le` & `bsAllStepsGood_fail_prob_le`: total failure probability across all
  `K_bs` adaptive binary-search steps is `≤ K_bs * (R_ph * t / n² + R_ph * t / n⁵)`.
-/

public section

namespace Papers.arxiv_2509_21729

open Finset Cslib.Probability.PMF
open scoped ENNReal

section CoinDistributions

/-- Independent Bernoulli(`p`) coin flips on all ordered vertex pairs `Fin n_V × Fin n_V`. -/
noncomputable def fullCoinPMF (n_V : ℕ) (p : ℝ) : PMF (Fin n_V × Fin n_V → Bool) :=
  Cslib.Probability.PMF.pi fun _ : Fin n_V × Fin n_V ↦ bernoulliReal p

/-- Independent pair of full-pair coin tables `(c₁, c₂)` with probabilities `(p₁, p₂)`. -/
noncomputable def coinPairPMF (n_V : ℕ) (p₁ p₂ : ℝ) :
    PMF ((Fin n_V × Fin n_V → Bool) × (Fin n_V × Fin n_V → Bool)) :=
  (fullCoinPMF n_V p₁).bind fun c₁ ↦ (fullCoinPMF n_V p₂).map fun c₂ ↦ (c₁, c₂)

/-- Product-Bernoulli coin distribution for one Algorithm 2 phase at density guess `D` across all
`K_z` ratio guesses and `t` peeling steps (100% independent of the input graph `G`). -/
noncomputable def phaseCoinsPMF (n_V K_z t n_param : ℕ) (ε D : ℝ) (zOf : Fin K_z → ℝ) :
    PMF (PhaseCoins n_V K_z t) :=
  Cslib.Probability.PMF.pi fun g : Fin K_z ↦
    Cslib.Probability.PMF.pi fun _ : Fin t ↦
      coinPairPMF n_V (sampleProb n_param ε (D / (2 * zOf g)))
        (sampleProb n_param ε (D * zOf g / 2))

/-- Independent per-phase coins for all density-grid indices `0 .. L_D - 1`. -/
noncomputable def singlePhaseGridCoinsPMF (n_V K_z t n_param L_D : ℕ)
    (ε : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ) : PMF (ℕ → PhaseCoins n_V K_z t) :=
  (Cslib.Probability.PMF.pi fun j : Fin L_D ↦
    phaseCoinsPMF n_V K_z t n_param ε (DOf j.val) zOf).map fun tbl idx ↦
      if h : idx < L_D then tbl ⟨idx, h⟩ else fun _ _ ↦ (fun _ ↦ false, fun _ ↦ false)

/-- Non-dependent append of `last` to `pref : Fin r → α`. -/
def snocConst {α : Type*} {r : ℕ} (pref : Fin r → α) (last : α) (i : Fin (r + 1)) : α :=
  if h : i.val < r then pref ⟨i.val, h⟩ else last

/-- Inductive i.i.d. sequence PMF built via `snocConst` (requires no `[Finite α]` instance). -/
noncomputable def snocPMF {α : Type*} (q : PMF α) : ∀ r : ℕ, PMF (Fin r → α)
  | 0 => PMF.pure Fin.elim0
  | r + 1 => (snocPMF q r).bind fun pref ↦ q.map fun last ↦ snocConst pref last

/-- Independent `R_ph`-phase grid coin sequence distribution. -/
noncomputable def iterPhasesGridCoinsPMF (n_V K_z t n_param L_D R_ph : ℕ)
    (ε : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ) :
    PMF (Fin R_ph → ℕ → PhaseCoins n_V K_z t) :=
  snocPMF (singlePhaseGridCoinsPMF n_V K_z t n_param L_D ε DOf zOf) R_ph

/-- Independent `K_bs`-step binary-search coin distribution (100% independent of `G`). -/
noncomputable def bsAllCoinsPMF (n_V K_z t n_param L_D R_ph K_bs : ℕ)
    (ε : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ) :
    PMF (Fin K_bs → Fin R_ph → ℕ → PhaseCoins n_V K_z t) :=
  snocPMF (iterPhasesGridCoinsPMF n_V K_z t n_param L_D R_ph ε DOf zOf) K_bs

end CoinDistributions

section ProductLemmas

private theorem pmf_map_eq_bind_pure {α β : Type*} (p : PMF α) (f : α → β) :
    p.map f = p.bind fun a ↦ PMF.pure (f a) := rfl

private theorem pmf_map_const {α β : Type*} (p : PMF α) (b : β) :
    p.map (fun _ ↦ b) = PMF.pure b := PMF.bind_const p (PMF.pure b)

private theorem pi_map_update {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ j, Finite (α j)] (p : ∀ j, PMF (α j)) (i : ι) (val : α i) :
    (Cslib.Probability.PMF.pi p).map (fun cs ↦ Function.update cs i val) =
      Cslib.Probability.PMF.pi (Function.update p i (PMF.pure val)) := by
  classical
  ext cs
  rw [PMF.map_apply, Cslib.Probability.PMF.pi_apply]
  by_cases hci : cs i = val
  · have hprod_rhs :
        (∏ j : ι, Function.update p i (PMF.pure val) j (cs j)) =
          ∏ j ∈ Finset.univ.erase i, p j (cs j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
        PMF.pure_apply, ite_eq_left hci, one_mul]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hprod_rhs]
    have hsum :
        (∑' x : ∀ j, α j,
          if cs = Function.update x i val then Cslib.Probability.PMF.pi p x else 0) =
          ∑' a : α i, Cslib.Probability.PMF.pi p (Function.update cs i a) := by
      have hbij :
          (∑' a : α i, Cslib.Probability.PMF.pi p (Function.update cs i a)) =
            ∑' a : α i,
              if cs = Function.update (Function.update cs i a) i val
              then Cslib.Probability.PMF.pi p (Function.update cs i a) else 0 := by
        refine tsum_congr fun a ↦ ?_
        rw [Function.update_idem, Function.update_eq_self_iff.mpr hci.symm, ite_eq_left rfl]
      rw [hbij]
      refine tsum_eq_tsum_of_ne_zero_bij (fun a ↦ Function.update cs i a.1) ?_ ?_ ?_
      · intro a₁ a₂ h
        apply Subtype.ext
        have := congrFun h i
        simpa [Function.update_self] using this
      · intro x hx
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hx
        refine ⟨⟨x i, ?_⟩, ?_⟩
        · simp only [Function.mem_support, ne_eq]
          have hupd : Function.update cs i (x i) = x := by
            funext j
            by_cases hj : j = i
            · subst hj; simp
            · rw [Function.update_of_ne hj, hx.1, Function.update_of_ne hj]
          rw [hupd]
          have hcsx : cs = Function.update x i val := hx.1
          simpa [hcsx] using hx.2
        · funext j
          dsimp only
          by_cases hj : j = i
          · subst hj; simp
          · rw [Function.update_of_ne hj, hx.1, Function.update_of_ne hj]
      · intro a; rfl
    refine Eq.trans (by convert hsum : _ =
        ∑' a : α i, Cslib.Probability.PMF.pi p (Function.update cs i a)) ?_
    have hfactor : ∀ a : α i,
        Cslib.Probability.PMF.pi p (Function.update cs i a) =
          p i a * ∏ j ∈ Finset.univ.erase i, p j (cs j) := fun a ↦ by
      rw [Cslib.Probability.PMF.pi_apply,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    simp_rw [hfactor]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  · have hzero_rhs : (∏ j : ι, Function.update p i (PMF.pure val) j (cs j)) = 0 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
        PMF.pure_apply, ite_eq_right hci, zero_mul]
    rw [hzero_rhs]
    refine (tsum_congr fun x ↦ ?_).trans tsum_zero
    have hne : cs ≠ Function.update x i val := fun h ↦ hci (by simpa using congrFun h i)
    exact ite_eq_right hne

private theorem pi_map_pair_indep {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ j, Finite (α j)] {β γ : Type*} (p : ∀ j, PMF (α j)) (i : ι)
    (f : (∀ j, α j) → β) (hf : ∀ cs val, f (Function.update cs i val) = f cs)
    (step : β → α i → γ) :
    (Cslib.Probability.PMF.pi p).map (fun cs ↦ step (f cs) (cs i)) =
      ((Cslib.Probability.PMF.pi p).map f).bind fun b ↦ (p i).map fun a ↦ step b a := by
  calc (Cslib.Probability.PMF.pi p).map (fun cs ↦ step (f cs) (cs i))
      = ((p i).bind fun val ↦ Cslib.Probability.PMF.pi (Function.update p i (PMF.pure val))).map
          (fun cs ↦ step (f cs) (cs i)) := by rw [Cslib.Probability.PMF.pi_bind_update p i]
    _ = (p i).bind fun val ↦
          (Cslib.Probability.PMF.pi (Function.update p i (PMF.pure val))).map
            (fun cs ↦ step (f cs) (cs i)) := PMF.map_bind ..
    _ = (p i).bind fun val ↦
          ((Cslib.Probability.PMF.pi p).map (fun cs ↦ Function.update cs i val)).map
            (fun cs ↦ step (f cs) (cs i)) := by
        congr 1; funext val; rw [pi_map_update p i val]
    _ = (p i).bind fun val ↦
          ((Cslib.Probability.PMF.pi p).map f).bind fun b ↦ PMF.pure (step b val) := by
        congr 1; funext val
        rw [PMF.map_comp, PMF.bind_map, pmf_map_eq_bind_pure]
        congr 1; funext cs
        dsimp only [Function.comp_apply]
        rw [hf cs val, Function.update_self]
    _ = ((Cslib.Probability.PMF.pi p).map f).bind fun b ↦
          (p i).bind fun val ↦ PMF.pure (step b val) := PMF.bind_comm ..
    _ = ((Cslib.Probability.PMF.pi p).map f).bind fun b ↦ (p i).map fun a ↦ step b a := rfl

/-- Restricting full-pair Bernoulli(`p`) coins on `Fin n_V × Fin n_V` to any edge set `E` yields
`edgeSamplePMF E p`. -/
theorem fullCoinPMF_map_restrict_eq_edgeSamplePMF {V : Type*} {n_V : ℕ}
    (eV : V ≃ Fin n_V) (E : Finset (V × V)) (p : ℝ) :
    (fullCoinPMF n_V p).map (fun c (e : E) ↦ c (eV e.1.1, eV e.1.2)) =
      edgeSamplePMF E p := by
  classical
  let ι := Fin n_V × Fin n_V
  let emb : E ↪ ι := ⟨fun e ↦ (eV e.1.1, eV e.1.2), fun e₁ e₂ h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Subtype.ext (Prod.ext (eV.injective h1) (eV.injective h2))⟩
  let S_im : Finset ι := Finset.univ.map emb
  have hemb : ∀ e : E, emb e = (eV e.1.1, eV e.1.2) := fun _ ↦ rfl
  have hmem_im : ∀ x : ι, x ∈ S_im ↔ (eV.symm x.1, eV.symm x.2) ∈ E := fun x ↦ by
    dsimp only [S_im]
    rw [Finset.mem_map]
    constructor
    · rintro ⟨e, _, rfl⟩
      rw [hemb]
      simp [eV.symm_apply_apply]
    · intro hx
      refine ⟨⟨(eV.symm x.1, eV.symm x.2), hx⟩, Finset.mem_univ _, ?_⟩
      rw [hemb]
      exact Prod.ext (eV.apply_symm_apply x.1) (eV.apply_symm_apply x.2)
  let eqv : (ι → Bool) ≃ (E → Bool) × ({x : ι // x ∉ S_im} → Bool) :=
    { toFun := fun c ↦ (fun e ↦ c (emb e), fun x ↦ c x.1)
      invFun := fun p' x ↦
        if h : x ∈ S_im then p'.1 ⟨(eV.symm x.1, eV.symm x.2), (hmem_im x).mp h⟩
        else p'.2 ⟨x, h⟩
      left_inv := fun c ↦ by
        funext x; dsimp only; by_cases h : x ∈ S_im
        · rw [dite_eq_left h, hemb]
          exact congrArg c (Prod.ext (eV.apply_symm_apply x.1) (eV.apply_symm_apply x.2))
        · rw [dite_eq_right h]
      right_inv := fun ⟨ω, r⟩ ↦ by
        ext e
        · dsimp only
          have he : emb e ∈ S_im := Finset.mem_map.mpr ⟨e, Finset.mem_univ e, rfl⟩
          rw [dite_eq_left he]
          congr 1; apply Subtype.ext; dsimp only
          rw [hemb]
          exact Prod.ext (eV.symm_apply_apply e.1.1) (eV.symm_apply_apply e.1.2)
        · dsimp only; rw [dite_eq_right e.2] }
  ext ω
  rw [PMF.map_apply, edgeSamplePMF_apply]
  rw [tsum_fintype, ← Equiv.sum_comp eqv.symm]
  have hterm : ∀ pr : (E → Bool) × ({x : ι // x ∉ S_im} → Bool),
      (if ω = (fun e : E ↦ eqv.symm pr (eV e.1.1, eV e.1.2))
        then fullCoinPMF n_V p (eqv.symm pr) else 0) =
        if pr.1 = ω then
          (∏ e : E, bernoulliReal p (ω e)) *
            (∏ x : {x : ι // x ∉ S_im}, bernoulliReal p (pr.2 x))
        else 0 := fun ⟨ω', r⟩ ↦ by
    have hfst : (fun e : E ↦ eqv.symm (ω', r) (eV e.1.1, eV e.1.2)) = ω' := by
      funext e
      have h := congrFun (congrArg Prod.fst (eqv.apply_symm_apply (ω', r))) e
      exact h
    rw [hfst]
    by_cases hEq : ω' = ω
    · subst hEq
      dsimp only
      rw [ite_eq_left rfl, ite_eq_left rfl]
      dsimp only [fullCoinPMF]
      rw [Cslib.Probability.PMF.pi_apply, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun x : ι ↦ x ∈ S_im)]
      congr 1
      · refine Finset.prod_bij (fun x _ ↦ ⟨(eV.symm x.1, eV.symm x.2), ?_⟩) ?_ ?_ ?_ ?_
        · rename_i hx; exact (hmem_im x).mp (Finset.mem_filter.mp hx).2
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ h
          have h1 := congrArg Subtype.val h
          simp only [Prod.mk.injEq] at h1
          exact Prod.ext (eV.symm.injective h1.1) (eV.symm.injective h1.2)
        · intro e _
          refine ⟨emb e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_map.mpr ⟨e, Finset.mem_univ e, rfl⟩⟩, ?_⟩
          apply Subtype.ext; dsimp only
          rw [hemb]
          exact Prod.ext (eV.symm_apply_apply e.1.1) (eV.symm_apply_apply e.1.2)
        · intro x hx
          have hxm : x ∈ S_im := (Finset.mem_filter.mp hx).2
          have hval : eqv.symm (ω', r) x = ω' ⟨(eV.symm x.1, eV.symm x.2), (hmem_im x).mp hxm⟩ :=
            dite_eq_left hxm
          rw [hval]
      · refine Finset.prod_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro x _
          exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩
        · intro x hx
          have hxm : x ∉ S_im := (Finset.mem_filter.mp hx).2
          have hval : eqv.symm (ω', r) x = r ⟨x, hxm⟩ := dite_eq_right hxm
          rw [hval]
    · dsimp only
      rw [ite_eq_right (Ne.symm hEq), ite_eq_right hEq]
  rw [Finset.sum_congr rfl fun pr _ ↦ by convert hterm pr]
  rw [Fintype.sum_prod_type]
  have hinner_sum : ∀ x : E → Bool,
      (∑ x_1 : {y : ι // y ∉ S_im} → Bool,
        if x = ω then (∏ e : E, bernoulliReal p (ω e)) *
          ∏ y : {y : ι // y ∉ S_im}, bernoulliReal p (x_1 y) else 0) =
      if x = ω then (∏ e : E, bernoulliReal p (ω e)) *
        ∑ x_1 : {y : ι // y ∉ S_im} → Bool,
          ∏ y : {y : ι // y ∉ S_im}, bernoulliReal p (x_1 y) else 0 := fun x ↦ by
    by_cases hx : x = ω
    · simp only [hx, ↓reduceIte, Finset.mul_sum]
    · simp only [hx, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [hinner_sum]
  rw [Finset.sum_ite_eq' Finset.univ ω, ite_eq_left (Finset.mem_univ ω)]
  have hsum_one : (∑ r : {x : ι // x ∉ S_im} → Bool,
      ∏ x : {x : ι // x ∉ S_im}, bernoulliReal p (r x)) = 1 := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    have hts := (bernoulliReal p).tsum_coe
    rwa [tsum_fintype] at hts
  rw [hsum_one, mul_one]

/-- Pushing `fullCoinPMF n_V p` through `sampledDigraph E` equals `sampleSubgraphPMF E p`. -/
theorem fullCoinPMF_map_sampledDigraph {V : Type*} {n_V : ℕ}
    (eV : V ≃ Fin n_V) (E : Finset (V × V)) (p : ℝ) :
    (fullCoinPMF n_V p).map (fun c ↦ sampledDigraph E fun e ↦ c (eV e.1.1, eV e.1.2)) =
      sampleSubgraphPMF E p := by
  rw [sampleSubgraphPMF_eq_map, ← fullCoinPMF_map_restrict_eq_edgeSamplePMF eV E p, PMF.map_comp]
  rfl

end ProductLemmas

section AlgorithmCoupling

/-- On non-frozen vertices, `sampledByCoins eV G c` and
`sampledDigraph (nonFrozenEdges G S T F₁ F₂)`
have identical left/right degrees and therefore identical `algMPCStepDet` transitions. -/
theorem algMPCStepDet_congr_nonFrozenEdges {V : Type*} {n_V : ℕ} (eV : V ≃ Fin n_V)
    (G : Digraph V) (S T F₁ F₂ : Finset V)
    (c₁ c₂ : Fin n_V × Fin n_V → Bool) (ε D z p₁ p₂ : ℝ) :
    let E := nonFrozenEdges G S T F₁ F₂
    algMPCStepDet S T F₁ F₂ (sampledByCoins eV G c₁) (sampledByCoins eV G c₂) ε D z p₁ p₂ =
      algMPCStepDet S T F₁ F₂
        (sampledDigraph E fun e ↦ c₁ (eV e.1.1, eV e.1.2))
        (sampledDigraph E fun e ↦ c₂ (eV e.1.1, eV e.1.2)) ε D z p₁ p₂ := by
  classical
  intro E
  have hdegL : ∀ u ∈ S \ F₁,
      degLeft (sampledByCoins eV G c₁) T u =
        degLeft (sampledDigraph E fun e ↦ c₁ (eV e.1.1, eV e.1.2)) T u := by
    intro u hu
    obtain ⟨huS, huNF⟩ := Finset.mem_sdiff.mp hu
    rw [degLeft_eq_card_filter, degLeft_eq_card_filter]
    congr 1; ext v
    simp only [Finset.mem_filter, sampledByCoins_adj_iff, sampledDigraph_adj_iff]
    constructor
    · rintro ⟨hvT, hadj, hc⟩
      refine ⟨hvT, ?_, hc⟩
      rw [mem_nonFrozenEdges, mem_edgesBetween]
      exact ⟨⟨huS, hvT, hadj⟩, fun h ↦ huNF h.1⟩
    · rintro ⟨hvT, hmem, hc⟩
      exact ⟨hvT, (mem_edgesBetween.mp (mem_nonFrozenEdges.mp hmem).1).2.2, hc⟩
  have hdegR : ∀ v ∈ T \ F₂,
      degRight (sampledByCoins eV G c₂) S v =
        degRight (sampledDigraph E fun e ↦ c₂ (eV e.1.1, eV e.1.2)) S v := by
    intro v hv
    obtain ⟨hvT, hvNF⟩ := Finset.mem_sdiff.mp hv
    rw [degRight_eq_card_filter, degRight_eq_card_filter]
    congr 1; ext u
    simp only [Finset.mem_filter, sampledByCoins_adj_iff, sampledDigraph_adj_iff]
    constructor
    · rintro ⟨huS, hadj, hc⟩
      refine ⟨huS, ?_, hc⟩
      rw [mem_nonFrozenEdges, mem_edgesBetween]
      exact ⟨⟨huS, hvT, hadj⟩, fun h ↦ hvNF h.2⟩
    · rintro ⟨huS, hmem, hc⟩
      exact ⟨huS, (mem_edgesBetween.mp (mem_nonFrozenEdges.mp hmem).1).2.2, hc⟩
  have hpeelL : mpcPeelLeft (sampledByCoins eV G c₁) S T F₁ p₁ (D / (2 * z)) =
      mpcPeelLeft (sampledDigraph E fun e ↦ c₁ (eV e.1.1, eV e.1.2)) S T F₁ p₁ (D / (2 * z)) := by
    ext u; simp only [mem_mpcPeelLeft]
    exact ⟨fun ⟨huS, huF, hd⟩ ↦ ⟨huS, huF, hdegL u (Finset.mem_sdiff.mpr ⟨huS, huF⟩) ▸ hd⟩,
      fun ⟨huS, huF, hd⟩ ↦ ⟨huS, huF, (hdegL u (Finset.mem_sdiff.mpr ⟨huS, huF⟩)).symm ▸ hd⟩⟩
  have hpeelR : mpcPeelRight (sampledByCoins eV G c₂) S T F₂ p₂ (D * z / 2) =
      mpcPeelRight (sampledDigraph E fun e ↦ c₂ (eV e.1.1, eV e.1.2)) S T F₂ p₂ (D * z / 2) := by
    ext v; simp only [mem_mpcPeelRight]
    exact ⟨fun ⟨hvT, hvF, hd⟩ ↦ ⟨hvT, hvF, hdegR v (Finset.mem_sdiff.mpr ⟨hvT, hvF⟩) ▸ hd⟩,
      fun ⟨hvT, hvF, hd⟩ ↦ ⟨hvT, hvF, (hdegR v (Finset.mem_sdiff.mpr ⟨hvT, hvF⟩)).symm ▸ hd⟩⟩
  by_cases hc : mpcStepEarlyCond S T
      (mpcPeelLeft (sampledByCoins eV G c₁) S T F₁ p₁ (D / (2 * z)))
      (mpcPeelRight (sampledByCoins eV G c₂) S T F₂ p₂ (D * z / 2)) F₁.card F₂.card ε z
  · rw [algMPCStepDet_of_early _ _ _ _ _ _ _ _ _ _ _ hc,
      algMPCStepDet_of_early _ _ _ _ _ _ _ _ _ _ _ (by rwa [← hpeelL, ← hpeelR])]
  · rw [algMPCStepDet_of_not_early _ _ _ _ _ _ _ _ _ _ _ hc,
      algMPCStepDet_of_not_early _ _ _ _ _ _ _ _ _ _ _ (by rwa [← hpeelL, ← hpeelR]),
      hpeelL, hpeelR]

/-- Pushing `phaseCoinsPMF` through deterministic `algMPCPhaseDet` at coordinate `g₀` equals
`algMPCWithAlpha` (when `t = mpcSteps n_param ε δ`). -/
theorem phaseCoinsPMF_map_eq_algMPCWithAlpha {V : Type*} {n_V K_z n_param : ℕ}
    (eV : V ≃ Fin n_V) (G : Digraph V) (S₀ T₀ : Finset V) (ε δ D α : ℝ)
    (zOf : Fin K_z → ℝ) (g₀ : Fin K_z) :
    let t := mpcSteps n_param ε δ
    (phaseCoinsPMF n_V K_z t n_param ε D zOf).map (fun c ↦
      let G₁ : ℕ → Digraph V := fun s ↦
        if hs : s < t then sampledByCoins eV G (c g₀ ⟨s, hs⟩).1 else G
      let G₂ : ℕ → Digraph V := fun s ↦
        if hs : s < t then sampledByCoins eV G (c g₀ ⟨s, hs⟩).2 else G
      algMPCPhaseDet G S₀ T₀ n_param t ε D (zOf g₀) α G₁ G₂) =
      algMPCWithAlpha G S₀ T₀ n_param ε δ D (zOf g₀) α := by
  intro t
  set z := zOf g₀
  set kS := D / (2 * z)
  set kT := D * z / 2
  set p₁ := sampleProb n_param ε kS
  set p₂ := sampleProb n_param ε kT
  set F₁ := frozenLeft G S₀ T₀ kS α
  set F₂ := frozenRight G S₀ T₀ kT α
  by_cases hfe : mpcFrozenEarlyCond S₀ T₀ F₁ F₂ z α
  · have hdet : ∀ c : PhaseCoins n_V K_z t,
        algMPCPhaseDet G S₀ T₀ n_param t ε D z α
          (fun s ↦ if hs : s < t then sampledByCoins eV G (c g₀ ⟨s, hs⟩).1 else G)
          (fun s ↦ if hs : s < t then sampledByCoins eV G (c g₀ ⟨s, hs⟩).2 else G) =
          ⟨S₀, T₀, true⟩ := fun _ ↦
      algMPCPhaseDet_of_early G S₀ T₀ n_param t ε D z α _ _ hfe
    simp_rw [hdet]
    rw [pmf_map_const]
    exact (algMPCWithAlpha_eq_pure_of_early G S₀ T₀ n_param ε δ D z α hfe).symm
  · rw [algMPCWithAlpha_eq_iter_of_not_early G S₀ T₀ n_param ε δ D z α hfe]
    have hdet : ∀ c : PhaseCoins n_V K_z t,
        algMPCPhaseDet G S₀ T₀ n_param t ε D z α
          (fun s ↦ if hs : s < t then sampledByCoins eV G (c g₀ ⟨s, hs⟩).1 else G)
          (fun s ↦ if hs : s < t then sampledByCoins eV G (c g₀ ⟨s, hs⟩).2 else G) =
          algMPCIterDet F₁ F₂
            (fun s ↦ if hs : s < t then sampledByCoins eV G (c g₀ ⟨s, hs⟩).1 else G)
            (fun s ↦ if hs : s < t then sampledByCoins eV G (c g₀ ⟨s, hs⟩).2 else G)
            ε D z p₁ p₂ t ⟨S₀, T₀, false⟩ := fun _ ↦
      algMPCPhaseDet_of_not_early G S₀ T₀ n_param t ε D z α _ _ hfe
    simp_rw [hdet]
    -- Project from `phaseCoinsPMF` to coordinate `g₀` (`Fin t → pair`) via `pi_map_eval`
    set pairPMF := coinPairPMF n_V p₁ p₂
    set seqPMF := Cslib.Probability.PMF.pi fun _ : Fin t ↦ pairPMF
    have hproj : (phaseCoinsPMF n_V K_z t n_param ε D zOf).map (fun c ↦ c g₀) = seqPMF :=
      Cslib.Probability.PMF.pi_map_eval _ g₀
    have hcomp :
        (phaseCoinsPMF n_V K_z t n_param ε D zOf).map (fun c ↦
          algMPCIterDet F₁ F₂
            (fun s ↦ if hs : s < t then sampledByCoins eV G (c g₀ ⟨s, hs⟩).1 else G)
            (fun s ↦ if hs : s < t then sampledByCoins eV G (c g₀ ⟨s, hs⟩).2 else G)
            ε D z p₁ p₂ t ⟨S₀, T₀, false⟩) =
        seqPMF.map (fun cs ↦
          algMPCIterDet F₁ F₂
            (fun s ↦ if hs : s < t then sampledByCoins eV G (cs ⟨s, hs⟩).1 else G)
            (fun s ↦ if hs : s < t then sampledByCoins eV G (cs ⟨s, hs⟩).2 else G)
            ε D z p₁ p₂ t ⟨S₀, T₀, false⟩) := by
      rw [← hproj, PMF.map_comp]; rfl
    rw [hcomp]
    -- Induct on `r ≤ t` using `pi_map_pair_indep`!
    have hiter_r : ∀ r ≤ t,
        seqPMF.map (fun cs ↦
          algMPCIterDet F₁ F₂
            (fun s ↦ if hs : s < t then sampledByCoins eV G (cs ⟨s, hs⟩).1 else G)
            (fun s ↦ if hs : s < t then sampledByCoins eV G (cs ⟨s, hs⟩).2 else G)
            ε D z p₁ p₂ r ⟨S₀, T₀, false⟩) =
          algMPCIterPMF G F₁ F₂ n_param ε D z r ⟨S₀, T₀, false⟩ := by
      intro r
      induction r with
      | zero =>
        intro _
        simp only [algMPCIterDet_zero, algMPCIterPMF_zero, pmf_map_const]
      | succ r ih =>
        intro hr
        have hindep : ∀ (cs : Fin t → (Fin n_V × Fin n_V → Bool) × (Fin n_V × Fin n_V → Bool))
            (val : (Fin n_V × Fin n_V → Bool) × (Fin n_V × Fin n_V → Bool)),
            algMPCIterDet F₁ F₂
              (fun s ↦ if hs : s < t then
                sampledByCoins eV G (Function.update cs ⟨r, hr⟩ val ⟨s, hs⟩).1 else G)
              (fun s ↦ if hs : s < t then
                sampledByCoins eV G (Function.update cs ⟨r, hr⟩ val ⟨s, hs⟩).2 else G)
              ε D z p₁ p₂ r ⟨S₀, T₀, false⟩ =
            algMPCIterDet F₁ F₂
              (fun s ↦ if hs : s < t then sampledByCoins eV G (cs ⟨s, hs⟩).1 else G)
              (fun s ↦ if hs : s < t then sampledByCoins eV G (cs ⟨s, hs⟩).2 else G)
              ε D z p₁ p₂ r ⟨S₀, T₀, false⟩ := by
          intro cs val
          have hgen : ∀ k ≤ r,
              algMPCIterDet F₁ F₂
                (fun s ↦ if hs : s < t then
                  sampledByCoins eV G (Function.update cs ⟨r, hr⟩ val ⟨s, hs⟩).1 else G)
                (fun s ↦ if hs : s < t then
                  sampledByCoins eV G (Function.update cs ⟨r, hr⟩ val ⟨s, hs⟩).2 else G)
                ε D z p₁ p₂ k ⟨S₀, T₀, false⟩ =
              algMPCIterDet F₁ F₂
                (fun s ↦ if hs : s < t then sampledByCoins eV G (cs ⟨s, hs⟩).1 else G)
                (fun s ↦ if hs : s < t then sampledByCoins eV G (cs ⟨s, hs⟩).2 else G)
                ε D z p₁ p₂ k ⟨S₀, T₀, false⟩ := by
            intro k
            induction k with
            | zero => intro _; rw [algMPCIterDet_zero, algMPCIterDet_zero]
            | succ k ihk =>
              intro hk
              rw [algMPCIterDet_succ, algMPCIterDet_succ, ihk (Nat.le_of_succ_le hk)]
              have hkt : k < t := by omega
              have hne : (⟨k, hkt⟩ : Fin t) ≠ ⟨r, hr⟩ := fun h ↦ by
                have := congrArg Fin.val h; dsimp only at this; omega
              simp only [hkt, ↓reduceDIte, Function.update_of_ne hne]
          exact hgen r le_rfl
        let stepFn (st : MPCAlgResult V)
            (val : (Fin n_V × Fin n_V → Bool) × (Fin n_V × Fin n_V → Bool)) : MPCAlgResult V :=
          if st.returnedEarly then st
          else algMPCStepDet st.left st.right F₁ F₂
            (sampledByCoins eV G val.1) (sampledByCoins eV G val.2) ε D z p₁ p₂
        have hstep_eq : (fun cs : Fin t → _ ↦
            algMPCIterDet F₁ F₂
              (fun s ↦ if hs : s < t then sampledByCoins eV G (cs ⟨s, hs⟩).1 else G)
              (fun s ↦ if hs : s < t then sampledByCoins eV G (cs ⟨s, hs⟩).2 else G)
              ε D z p₁ p₂ (r + 1) ⟨S₀, T₀, false⟩) =
            fun cs ↦ stepFn (algMPCIterDet F₁ F₂
              (fun s ↦ if hs : s < t then sampledByCoins eV G (cs ⟨s, hs⟩).1 else G)
              (fun s ↦ if hs : s < t then sampledByCoins eV G (cs ⟨s, hs⟩).2 else G)
              ε D z p₁ p₂ r ⟨S₀, T₀, false⟩) (cs ⟨r, hr⟩) := by
          funext cs; rw [algMPCIterDet_succ]; dsimp only [stepFn]
          have hrt : r < t := hr
          simp only [hrt, ↓reduceDIte]
        rw [hstep_eq, pi_map_pair_indep (fun _ : Fin t ↦ pairPMF) ⟨r, hr⟩ _ hindep stepFn,
          ih (Nat.le_of_succ_le hr), algMPCIterPMF_succ]
        congr 1; funext st
        dsimp only [stepFn, pairPMF, coinPairPMF]
        by_cases hre : st.returnedEarly = true
        · rw [algMPCStepPMF_of_returnedEarly G F₁ F₂ n_param ε D z hre]
          simp only [hre, ↓reduceIte, pmf_map_const]
        · have hrf : st.returnedEarly = false := Bool.eq_false_iff.mpr hre
          rw [algMPCStepPMF_of_not_returnedEarly G F₁ F₂ n_param ε D z hrf]
          simp only [hrf, Bool.false_eq_true, ↓reduceIte]
          set E := nonFrozenEdges G st.left st.right F₁ F₂
          rw [PMF.map_bind]
          have hinner : ∀ c₁,
              ((fullCoinPMF n_V p₂).map fun c₂ ↦ (c₁, c₂)).map
                (fun val ↦ algMPCStepDet st.left st.right F₁ F₂
                  (sampledByCoins eV G val.1) (sampledByCoins eV G val.2) ε D z p₁ p₂) =
              (sampleSubgraphPMF E p₂).map fun G₂ ↦
                algMPCStepDet st.left st.right F₁ F₂
                  (sampledDigraph E fun e ↦ c₁ (eV e.1.1, eV e.1.2)) G₂ ε D z p₁ p₂ := fun c₁ ↦ by
            rw [← fullCoinPMF_map_sampledDigraph eV E p₂, PMF.map_comp, PMF.map_comp]
            congr 1; funext c₂
            exact algMPCStepDet_congr_nonFrozenEdges eV G st.left st.right F₁ F₂ c₁ c₂ ε D z p₁ p₂
          simp_rw [hinner]
          rw [← fullCoinPMF_map_sampledDigraph eV E p₁, PMF.bind_map]
          rfl
    exact hiter_r t le_rfl

/-- Pushing `iterPhasesGridCoinsPMF` through deterministic `algMPCIterPhasesDet` at grid index
`mid < L_D` and ratio guess `g₀` equals `algMPCIterPhases`. -/
theorem iterPhasesGridCoinsPMF_map_eq_algMPCIterPhases {V : Type*}
    {n_V K_z n_param L_D R_ph : ℕ} (eV : V ≃ Fin n_V) (G : Digraph V)
    (ε δ α : ℝ) (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ) (g₀ : Fin K_z)
    {mid : ℕ} (hmid : mid < L_D) (st₀ : MPCPhaseState V) :
    let t := mpcSteps n_param ε δ
    (iterPhasesGridCoinsPMF n_V K_z t n_param L_D R_ph ε DOf zOf).map (fun coinsSeq ↦
      algMPCIterPhasesDet eV G n_param ε (DOf mid) α zOf g₀ R_ph
        (fun ph ↦ coinsSeq ph mid) st₀) =
      algMPCIterPhases G n_param ε δ (DOf mid) (zOf g₀) α R_ph st₀ := by
  intro t
  have hsingle_marg :
      (singlePhaseGridCoinsPMF n_V K_z t n_param L_D ε DOf zOf).map (fun tbl ↦ tbl mid) =
        phaseCoinsPMF n_V K_z t n_param ε (DOf mid) zOf := by
    dsimp only [singlePhaseGridCoinsPMF]
    rw [PMF.map_comp]
    have hfun : (fun tbl : Fin L_D → PhaseCoins n_V K_z t ↦
        if h : mid < L_D then tbl ⟨mid, h⟩ else fun _ _ ↦ (fun _ ↦ false, fun _ ↦ false)) =
        fun tbl ↦ tbl ⟨mid, hmid⟩ := funext fun _ ↦ dite_eq_left hmid
    exact (congrArg (PMF.map · _) hfun).trans
      (Cslib.Probability.PMF.pi_map_eval _ (⟨mid, hmid⟩ : Fin L_D))
  induction R_ph with
  | zero =>
    dsimp only [iterPhasesGridCoinsPMF, snocPMF]
    rw [algMPCIterPhases_zero, pmf_map_eq_bind_pure, PMF.pure_bind, algMPCIterPhasesDet_zero]
  | succ r ih =>
    dsimp only [iterPhasesGridCoinsPMF, snocPMF]
    rw [algMPCIterPhases_succ, PMF.map_bind]
    have hstep : ∀ pref : Fin r → ℕ → PhaseCoins n_V K_z t,
        ((singlePhaseGridCoinsPMF n_V K_z t n_param L_D ε DOf zOf).map
            (fun last ↦ snocConst pref last)).map (fun coinsSeq ↦
          algMPCIterPhasesDet eV G n_param ε (DOf mid) α zOf g₀ (r + 1)
            (fun ph ↦ coinsSeq ph mid) st₀) =
        (algMPCWithAlpha G
            (algMPCIterPhasesDet eV G n_param ε (DOf mid) α zOf g₀ r
              (fun ph ↦ pref ph mid) st₀).curS
            (algMPCIterPhasesDet eV G n_param ε (DOf mid) α zOf g₀ r
              (fun ph ↦ pref ph mid) st₀).curT
            n_param ε δ (DOf mid) (zOf g₀) α).map fun res ↦
          let st' := algMPCIterPhasesDet eV G n_param ε (DOf mid) α zOf g₀ r
            (fun ph ↦ pref ph mid) st₀
          let pot := match st'.potential with
            | some p => some p
            | none => if res.returnedEarly then some (res.left, res.right) else none
          ⟨res.left, res.right, pot⟩ := fun pref ↦ by
      rw [PMF.map_comp]
      have hfn :
          ((fun coinsSeq : Fin (r + 1) → ℕ → PhaseCoins n_V K_z t ↦
              algMPCIterPhasesDet eV G n_param ε (DOf mid) α zOf g₀ (r + 1)
                (fun ph ↦ coinsSeq ph mid) st₀) ∘
            fun last ↦ snocConst pref last) =
          (fun last : ℕ → PhaseCoins n_V K_z t ↦
            let st' := algMPCIterPhasesDet eV G n_param ε (DOf mid) α zOf g₀ r
              (fun ph ↦ pref ph mid) st₀
            let c := last mid
            let G₁ : ℕ → Digraph V := fun s ↦
              if hs : s < t then sampledByCoins eV G (c g₀ ⟨s, hs⟩).1 else G
            let G₂ : ℕ → Digraph V := fun s ↦
              if hs : s < t then sampledByCoins eV G (c g₀ ⟨s, hs⟩).2 else G
            algMPCPhaseStateStep G n_param t ε (DOf mid) (zOf g₀) α G₁ G₂ st') := by
        funext last
        dsimp only [Function.comp_apply]
        rw [algMPCIterPhasesDet_succ]
        have hpref : (fun j : Fin r ↦ snocConst pref last ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ mid) =
            fun j ↦ pref j mid := funext fun j ↦ by
          dsimp only [snocConst]; rw [dite_eq_left j.isLt]
        have hlast : snocConst pref last ⟨r, Nat.lt_succ_self r⟩ mid = last mid := by
          dsimp only [snocConst]; rw [dite_eq_right (Nat.lt_irrefl r)]
        rw [hpref, hlast]
      rw [hfn]
      set st' := algMPCIterPhasesDet eV G n_param ε (DOf mid) α zOf g₀ r
        (fun ph ↦ pref ph mid) st₀
      rw [← phaseCoinsPMF_map_eq_algMPCWithAlpha eV G st'.curS st'.curT ε δ (DOf mid) α zOf g₀,
        ← hsingle_marg, PMF.map_comp, PMF.map_comp]
      rfl
    simp_rw [hstep]
    rw [← ih, PMF.bind_map]
    rfl

end AlgorithmCoupling

section MaxDegAndFailureBounds

/-- Per-phase `PhaseGoodMaxDeg` failure probability bound: for non-frozen sets `F₁ = frozenLeft`,
`F₂ = frozenRight` with `|S| + |T| ≤ n`, `α ≥ 1`, `d_cap ≥ t * ⌈36 log n / ε² * α⌉₊`,
`PhaseGoodMaxDeg` fails under `phaseCoinsPMF` with probability at most `t / n⁵`. -/
theorem phaseGoodMaxDeg_bad_prob_le {V : Type*} [DecidableEq V] {n_V K_z t n_param : ℕ}
    (eV : V ≃ Fin n_V) (G : Digraph V) (S T : Finset V) (hn : 2 ≤ n_param)
    (hn_ge : S.card + T.card ≤ n_param) {ε D α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hD : 0 < D) (hα : 1 ≤ α) (zOf : Fin K_z → ℝ) (g₀ : Fin K_z) (hz : 0 < zOf g₀)
    {d_cap : ℕ} (hd_cap : t * ⌈36 * Real.log (n_param : ℝ) / ε ^ 2 * α⌉₊ ≤ d_cap) :
    let F₁ := frozenLeft G S T (D / (2 * zOf g₀)) α
    let F₂ := frozenRight G S T (D * zOf g₀ / 2) α
    ((phaseCoinsPMF n_V K_z t n_param ε D zOf).toOuterMeasure
      {c | ¬PhaseGoodMaxDeg eV S T F₁ F₂
        (fun s ↦ sampledByCoins eV G (c g₀ s).1)
        (fun s ↦ sampledByCoins eV G (c g₀ s).2) d_cap}).toReal ≤
      (t : ℝ) / (n_param : ℝ) ^ 5 := by
  classical
  intro F₁ F₂
  set z := zOf g₀
  set kS := D / (2 * z)
  set kT := D * z / 2
  set p₁ := sampleProb n_param ε kS
  set p₂ := sampleProb n_param ε kT
  set B_step : ℕ := ⌈36 * Real.log (n_param : ℝ) / ε ^ 2 * α⌉₊
  set E := nonFrozenEdges G S T F₁ F₂
  have hE_sub : E ⊆ S ×ˢ T := nonFrozenEdges_subset_product G S T F₁ F₂
  have hkS : 0 < kS := by positivity
  have hkT : 0 < kT := by positivity
  -- Define per-step bad event for `s : Fin t`
  let badStep (s : Fin t) : Set (PhaseCoins n_V K_z t) :=
    {c | (∃ u ∈ S \ F₁, 36 * Real.log (n_param : ℝ) / ε ^ 2 * α ≤
            (degLeft (sampledByCoins eV G (c g₀ s).1) T u : ℝ)) ∨
         (∃ v ∈ T \ F₂, 36 * Real.log (n_param : ℝ) / ε ^ 2 * α ≤
            (degRight (sampledByCoins eV G (c g₀ s).2) S v : ℝ))}
  have hsub_union :
      {c : PhaseCoins n_V K_z t | ¬PhaseGoodMaxDeg eV S T F₁ F₂
        (fun s ↦ sampledByCoins eV G (c g₀ s).1)
        (fun s ↦ sampledByCoins eV G (c g₀ s).2) d_cap} ⊆
      ⋃ s ∈ (Finset.univ : Finset (Fin t)), badStep s := by
    intro c hc
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    apply hc
    constructor
    · intro u hu_nf
      have hsub_u :
          @Finset.filter (Fin n_V)
            (fun v ↦ eV.symm v ∈ T \ F₂ ∧
              ∃ s : Fin t, (sampledByCoins eV G (c g₀ s).1).Adj (eV.symm u) (eV.symm v))
            (Classical.decPred _) Finset.univ ⊆
          Finset.univ.biUnion fun s : Fin t ↦
            @Finset.filter (Fin n_V)
              (fun v ↦ eV.symm v ∈ T ∧ (sampledByCoins eV G (c g₀ s).1).Adj (eV.symm u) (eV.symm v))
              (Classical.decPred _) Finset.univ := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hv ⊢
        obtain ⟨hv_sdiff, s, hs⟩ := hv
        exact ⟨s, (Finset.mem_sdiff.mp hv_sdiff).1, hs⟩
      have hcard_s : ∀ s : Fin t,
          (@Finset.filter (Fin n_V)
            (fun v ↦ eV.symm v ∈ T ∧ (sampledByCoins eV G (c g₀ s).1).Adj (eV.symm u) (eV.symm v))
            (Classical.decPred _) Finset.univ).card ≤ B_step := fun s ↦ by
        have hlt_real : (degLeft (sampledByCoins eV G (c g₀ s).1) T (eV.symm u) : ℝ) <
            36 * Real.log (n_param : ℝ) / ε ^ 2 * α := by
          have hn' := hnot s (Finset.mem_univ s)
          simp only [badStep, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hn'
          exact hn'.1 (eV.symm u) hu_nf
        have hle_B : degLeft (sampledByCoins eV G (c g₀ s).1) T (eV.symm u) ≤ B_step :=
          Nat.le_of_lt_succ (by
            have h1 : (degLeft (sampledByCoins eV G (c g₀ s).1) T (eV.symm u) : ℝ) < (B_step : ℝ) :=
              lt_of_lt_of_le hlt_real (Nat.le_ceil _)
            have h2 : degLeft (sampledByCoins eV G (c g₀ s).1) T (eV.symm u) < B_step := by
              exact_mod_cast h1
            omega)
        have heq_deg : (@Finset.filter (Fin n_V)
            (fun v ↦ eV.symm v ∈ T ∧ (sampledByCoins eV G (c g₀ s).1).Adj (eV.symm u) (eV.symm v))
            (Classical.decPred _) Finset.univ).card =
            degLeft (sampledByCoins eV G (c g₀ s).1) T (eV.symm u) := by
          rw [degLeft_eq_card_filter]
          refine Finset.card_bij (fun (v : Fin n_V) _ ↦ eV.symm v) ?_ ?_ ?_
          · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv
          · intro _ _ _ _ h; exact eV.symm.injective h
          · intro y hy; simp only [Finset.mem_filter] at hy
            exact ⟨eV y, by simp [eV.symm_apply_apply, hy.1, hy.2], eV.symm_apply_apply y⟩
        omega
      calc _ ≤ (Finset.univ.biUnion fun s : Fin t ↦ _).card := Finset.card_le_card hsub_u
        _ ≤ ∑ s : Fin t, _ := Finset.card_biUnion_le
        _ ≤ ∑ _s : Fin t, B_step := Finset.sum_le_sum fun s _ ↦ hcard_s s
        _ = t * B_step := by simp
        _ ≤ d_cap := hd_cap
    · intro v hv_nf
      have hsub_v :
          @Finset.filter (Fin n_V)
            (fun u ↦ eV.symm u ∈ S \ F₁ ∧
              ∃ s : Fin t, (sampledByCoins eV G (c g₀ s).2).Adj (eV.symm u) (eV.symm v))
            (Classical.decPred _) Finset.univ ⊆
          Finset.univ.biUnion fun s : Fin t ↦
            @Finset.filter (Fin n_V)
              (fun u ↦ eV.symm u ∈ S ∧ (sampledByCoins eV G (c g₀ s).2).Adj (eV.symm u) (eV.symm v))
              (Classical.decPred _) Finset.univ := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hu ⊢
        obtain ⟨hu_sdiff, s, hs⟩ := hu
        exact ⟨s, (Finset.mem_sdiff.mp hu_sdiff).1, hs⟩
      have hcard_s : ∀ s : Fin t,
          (@Finset.filter (Fin n_V)
            (fun u ↦ eV.symm u ∈ S ∧ (sampledByCoins eV G (c g₀ s).2).Adj (eV.symm u) (eV.symm v))
            (Classical.decPred _) Finset.univ).card ≤ B_step := fun s ↦ by
        have hlt_real : (degRight (sampledByCoins eV G (c g₀ s).2) S (eV.symm v) : ℝ) <
            36 * Real.log (n_param : ℝ) / ε ^ 2 * α := by
          have hn' := hnot s (Finset.mem_univ s)
          simp only [badStep, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hn'
          exact hn'.2 (eV.symm v) hv_nf
        have hle_B : degRight (sampledByCoins eV G (c g₀ s).2) S (eV.symm v) ≤ B_step :=
          Nat.le_of_lt_succ (by
            have h1 :
                (degRight (sampledByCoins eV G (c g₀ s).2) S (eV.symm v) : ℝ) < (B_step : ℝ) :=
              lt_of_lt_of_le hlt_real (Nat.le_ceil _)
            have h2 : degRight (sampledByCoins eV G (c g₀ s).2) S (eV.symm v) < B_step := by
              exact_mod_cast h1
            omega)
        have heq_deg : (@Finset.filter (Fin n_V)
            (fun u ↦ eV.symm u ∈ S ∧ (sampledByCoins eV G (c g₀ s).2).Adj (eV.symm u) (eV.symm v))
            (Classical.decPred _) Finset.univ).card =
            degRight (sampledByCoins eV G (c g₀ s).2) S (eV.symm v) := by
          rw [degRight_eq_card_filter]
          refine Finset.card_bij (fun (u : Fin n_V) _ ↦ eV.symm u) ?_ ?_ ?_
          · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu
          · intro _ _ _ _ h; exact eV.symm.injective h
          · intro x hx; simp only [Finset.mem_filter] at hx
            exact ⟨eV x, by simp [eV.symm_apply_apply, hx.1, hx.2], eV.symm_apply_apply x⟩
        omega
      calc _ ≤ (Finset.univ.biUnion fun s : Fin t ↦ _).card := Finset.card_le_card hsub_v
        _ ≤ ∑ s : Fin t, _ := Finset.card_biUnion_le
        _ ≤ ∑ _s : Fin t, B_step := Finset.sum_le_sum fun s _ ↦ hcard_s s
        _ = t * B_step := by simp
        _ ≤ d_cap := hd_cap
  -- Bound each `badStep s` by `1 / n⁵` via `sample_left/right_maxDeg_bad_prob_le`!
  have hbad_s : ∀ s : Fin t,
      ((phaseCoinsPMF n_V K_z t n_param ε D zOf).toOuterMeasure (badStep s)).toReal ≤
        1 / (n_param : ℝ) ^ 5 := fun s ↦ by
    have hmarg1 :
        (phaseCoinsPMF n_V K_z t n_param ε D zOf).map
          (fun c ↦ sampledDigraph E fun e ↦ (c g₀ s).1 (eV e.1.1, eV e.1.2)) =
          sampleSubgraphPMF E p₁ := by
      have h1 : (phaseCoinsPMF n_V K_z t n_param ε D zOf).map (fun c ↦ (c g₀ s).1) =
          fullCoinPMF n_V p₁ := by
        have hp1 : (phaseCoinsPMF n_V K_z t n_param ε D zOf).map (fun c ↦ c g₀ s) =
            coinPairPMF n_V p₁ p₂ := by
          have ha := Cslib.Probability.PMF.pi_map_eval
            (fun g : Fin K_z ↦ Cslib.Probability.PMF.pi fun _ : Fin t ↦
              coinPairPMF n_V (sampleProb n_param ε (D / (2 * zOf g)))
                (sampleProb n_param ε (D * zOf g / 2))) g₀
          have hb := Cslib.Probability.PMF.pi_map_eval
            (fun _ : Fin t ↦ coinPairPMF n_V p₁ p₂) s
          calc (phaseCoinsPMF n_V K_z t n_param ε D zOf).map (fun c ↦ c g₀ s)
              = ((phaseCoinsPMF n_V K_z t n_param ε D zOf).map (fun c ↦ c g₀)).map
                  (fun cs ↦ cs s) := by rw [PMF.map_comp]; rfl
            _ = _ := by dsimp only [phaseCoinsPMF]; rw [ha]; exact hb
        have hfst : (coinPairPMF n_V p₁ p₂).map Prod.fst = fullCoinPMF n_V p₁ := by
          dsimp only [coinPairPMF]
          rw [PMF.map_bind]
          have h1' : ∀ c₁ : Fin n_V × Fin n_V → Bool,
              ((fullCoinPMF n_V p₂).map fun c₂ ↦ (c₁, c₂)).map Prod.fst =
              PMF.pure c₁ := fun c₁ ↦ by
            rw [PMF.map_comp]
            change (fullCoinPMF n_V p₂).map (fun _ ↦ c₁) = PMF.pure c₁
            exact pmf_map_const _ c₁
          simp_rw [h1']; exact PMF.bind_pure _
        calc (phaseCoinsPMF n_V K_z t n_param ε D zOf).map (fun c ↦ (c g₀ s).1)
            = ((phaseCoinsPMF n_V K_z t n_param ε D zOf).map (fun c ↦ c g₀ s)).map Prod.fst := by
              rw [PMF.map_comp]; rfl
          _ = fullCoinPMF n_V p₁ := by rw [hp1, hfst]
      rw [← fullCoinPMF_map_sampledDigraph eV E p₁, ← h1, PMF.map_comp]; rfl
    have hmarg2 :
        (phaseCoinsPMF n_V K_z t n_param ε D zOf).map
          (fun c ↦ sampledDigraph E fun e ↦ (c g₀ s).2 (eV e.1.1, eV e.1.2)) =
          sampleSubgraphPMF E p₂ := by
      have h2 : (phaseCoinsPMF n_V K_z t n_param ε D zOf).map (fun c ↦ (c g₀ s).2) =
          fullCoinPMF n_V p₂ := by
        have hp1 : (phaseCoinsPMF n_V K_z t n_param ε D zOf).map (fun c ↦ c g₀ s) =
            coinPairPMF n_V p₁ p₂ := by
          have ha := Cslib.Probability.PMF.pi_map_eval
            (fun g : Fin K_z ↦ Cslib.Probability.PMF.pi fun _ : Fin t ↦
              coinPairPMF n_V (sampleProb n_param ε (D / (2 * zOf g)))
                (sampleProb n_param ε (D * zOf g / 2))) g₀
          have hb := Cslib.Probability.PMF.pi_map_eval
            (fun _ : Fin t ↦ coinPairPMF n_V p₁ p₂) s
          calc (phaseCoinsPMF n_V K_z t n_param ε D zOf).map (fun c ↦ c g₀ s)
              = ((phaseCoinsPMF n_V K_z t n_param ε D zOf).map (fun c ↦ c g₀)).map
                  (fun cs ↦ cs s) := by rw [PMF.map_comp]; rfl
            _ = _ := by dsimp only [phaseCoinsPMF]; rw [ha]; exact hb
        have hsnd : (coinPairPMF n_V p₁ p₂).map Prod.snd = fullCoinPMF n_V p₂ := by
          dsimp only [coinPairPMF]
          rw [PMF.map_bind]
          have h2' : ∀ c₁ : Fin n_V × Fin n_V → Bool,
              ((fullCoinPMF n_V p₂).map fun c₂ ↦ (c₁, c₂)).map Prod.snd =
              fullCoinPMF n_V p₂ := fun c₁ ↦ by
            rw [PMF.map_comp]
            change (fullCoinPMF n_V p₂).map id = fullCoinPMF n_V p₂
            exact PMF.map_id _
          simp_rw [h2']; exact PMF.bind_const _ _
        calc (phaseCoinsPMF n_V K_z t n_param ε D zOf).map (fun c ↦ (c g₀ s).2)
            = ((phaseCoinsPMF n_V K_z t n_param ε D zOf).map (fun c ↦ c g₀ s)).map Prod.snd := by
              rw [PMF.map_comp]; rfl
          _ = fullCoinPMF n_V p₂ := by rw [hp1, hsnd]
      rw [← fullCoinPMF_map_sampledDigraph eV E p₂, ← h2, PMF.map_comp]; rfl
    have hdegL_eq : ∀ (c : PhaseCoins n_V K_z t) (u : V), u ∈ S \ F₁ →
        degLeft (sampledByCoins eV G (c g₀ s).1) T u =
          degLeft (sampledDigraph E fun e ↦ (c g₀ s).1 (eV e.1.1, eV e.1.2)) T u := by
      intro c u hu; obtain ⟨huS, huNF⟩ := Finset.mem_sdiff.mp hu
      rw [degLeft_eq_card_filter, degLeft_eq_card_filter]; congr 1; ext v
      simp only [Finset.mem_filter, sampledByCoins_adj_iff, sampledDigraph_adj_iff]
      constructor
      · rintro ⟨hvT, hadj, hc⟩
        exact ⟨hvT,
          mem_nonFrozenEdges.mpr ⟨mem_edgesBetween.mpr ⟨huS, hvT, hadj⟩, fun h ↦ huNF h.1⟩, hc⟩
      · rintro ⟨hvT, hmem, hc⟩
        exact ⟨hvT, (mem_edgesBetween.mp (mem_nonFrozenEdges.mp hmem).1).2.2, hc⟩
    have hdegR_eq : ∀ (c : PhaseCoins n_V K_z t) (v : V), v ∈ T \ F₂ →
        degRight (sampledByCoins eV G (c g₀ s).2) S v =
          degRight (sampledDigraph E fun e ↦ (c g₀ s).2 (eV e.1.1, eV e.1.2)) S v := by
      intro c v hv; obtain ⟨hvT, hvNF⟩ := Finset.mem_sdiff.mp hv
      rw [degRight_eq_card_filter, degRight_eq_card_filter]; congr 1; ext u
      simp only [Finset.mem_filter, sampledByCoins_adj_iff, sampledDigraph_adj_iff]
      constructor
      · rintro ⟨huS, hadj, hc⟩
        exact ⟨huS,
          mem_nonFrozenEdges.mpr ⟨mem_edgesBetween.mpr ⟨huS, hvT, hadj⟩, fun h ↦ hvNF h.2⟩, hc⟩
      · rintro ⟨huS, hmem, hc⟩
        exact ⟨huS, (mem_edgesBetween.mp (mem_nonFrozenEdges.mp hmem).1).2.2, hc⟩
    set evL : Set (Digraph V) :=
      {H | ∃ u ∈ S \ F₁, 36 * Real.log (n_param : ℝ) / ε ^ 2 * α ≤ (degLeft H T u : ℝ)}
    set evR : Set (Digraph V) :=
      {H | ∃ v ∈ T \ F₂, 36 * Real.log (n_param : ℝ) / ε ^ 2 * α ≤ (degRight H S v : ℝ)}
    have hsub_lr : badStep s ⊆
        ((fun c : PhaseCoins n_V K_z t ↦
            sampledDigraph E fun e ↦ (c g₀ s).1 (eV e.1.1, eV e.1.2)) ⁻¹' evL) ∪
        ((fun c : PhaseCoins n_V K_z t ↦
            sampledDigraph E fun e ↦ (c g₀ s).2 (eV e.1.1, eV e.1.2)) ⁻¹' evR) := by
      intro c hc
      rcases hc with ⟨u, hu, hle⟩ | ⟨v, hv, hle⟩
      · left; exact ⟨u, hu, hdegL_eq c u hu ▸ hle⟩
      · right; exact ⟨v, hv, hdegR_eq c v hv ▸ hle⟩
    have hL_bd : ((sampleSubgraphPMF E p₁).toOuterMeasure evL).toReal ≤
        ((S \ F₁).card : ℝ) / (n_param : ℝ) ^ 6 :=
      sample_left_maxDeg_bad_prob_le hE_sub hn hε0 hε1 hkS hα fun u hu ↦ by
        obtain ⟨huS, huNF⟩ := Finset.mem_sdiff.mp hu
        rw [edgeDegLeft_nonFrozenEdges G huS huNF]
        exact degLeft_le_of_not_mem_frozenLeft G huS huNF
    have hR_bd : ((sampleSubgraphPMF E p₂).toOuterMeasure evR).toReal ≤
        ((T \ F₂).card : ℝ) / (n_param : ℝ) ^ 6 :=
      sample_right_maxDeg_bad_prob_le hE_sub hn hε0 hε1 hkT hα fun v hv ↦ by
        obtain ⟨hvT, hvNF⟩ := Finset.mem_sdiff.mp hv
        rw [edgeDegRight_nonFrozenEdges G hvT hvNF]
        exact degRight_le_of_not_mem_frozenRight G hvT hvNF
    have h1 :=
      (toOuterMeasure_toReal_mono_set (phaseCoinsPMF n_V K_z t n_param ε D zOf) hsub_lr).trans
        (toOuterMeasure_union_toReal_le (phaseCoinsPMF n_V K_z t n_param ε D zOf) _ _)
    rw [← PMF.toOuterMeasure_map_apply, hmarg1, ← PMF.toOuterMeasure_map_apply, hmarg2] at h1
    have hcard_le : ((S \ F₁).card : ℝ) + ((T \ F₂).card : ℝ) ≤ (n_param : ℝ) := by
      have h1' : (S \ F₁).card ≤ S.card := Finset.card_le_card Finset.sdiff_subset
      have h2' : (T \ F₂).card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
      exact_mod_cast (by omega : (S \ F₁).card + (T \ F₂).card ≤ n_param)
    have hn_pos : (0 : ℝ) < n_param := by exact_mod_cast (show 0 < n_param by omega)
    calc _ ≤ ((S \ F₁).card : ℝ) / (n_param : ℝ) ^ 6 + ((T \ F₂).card : ℝ) / (n_param : ℝ) ^ 6 :=
          h1.trans (add_le_add hL_bd hR_bd)
      _ = (((S \ F₁).card : ℝ) + ((T \ F₂).card : ℝ)) / (n_param : ℝ) ^ 6 := by ring
      _ ≤ (n_param : ℝ) / (n_param : ℝ) ^ 6 :=
          div_le_div_of_nonneg_right hcard_le (by positivity)
      _ = 1 / (n_param : ℝ) ^ 5 := by field_simp [hn_pos.ne']
  calc _ ≤ ∑ s ∈ (Finset.univ : Finset (Fin t)),
          ((phaseCoinsPMF n_V K_z t n_param ε D zOf).toOuterMeasure (badStep s)).toReal :=
        (toOuterMeasure_toReal_mono_set _ hsub_union).trans
          (toOuterMeasure_biUnion_toReal_le _ Finset.univ badStep)
    _ ≤ ∑ _s : Fin t, (1 / (n_param : ℝ) ^ 5) := Finset.sum_le_sum fun s _ ↦ hbad_s s
    _ = (t : ℝ) / (n_param : ℝ) ^ 5 := by simp [div_eq_mul_inv]

/-- Failure probability of `PhaseGoodAllPhases` across `R_ph` phases under `iterPhasesGridCoinsPMF`
at `mid < L_D` is at most `R_ph * t / n⁵`. -/
theorem phaseGoodAllPhases_fail_prob_le {V : Type*} [Fintype V] [DecidableEq V]
    {n_V K_z n_param L_D R_ph : ℕ} (eV : V ≃ Fin n_V) (G : Digraph V)
    (hn : 2 ≤ n_param) (hn_ge : 2 * Fintype.card V ≤ n_param)
    {ε δ α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hα : 1 ≤ α)
    (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ) (g₀ : Fin K_z) (hz : 0 < zOf g₀)
    {mid : ℕ} (hmid : mid < L_D) (hD : 0 < DOf mid)
    {d_cap : ℕ} (hd_cap : mpcSteps n_param ε δ *
      ⌈36 * Real.log (n_param : ℝ) / ε ^ 2 * α⌉₊ ≤ d_cap)
    (st₀ : MPCPhaseState V) :
    let t := mpcSteps n_param ε δ
    ((iterPhasesGridCoinsPMF n_V K_z t n_param L_D R_ph ε DOf zOf).toOuterMeasure
      {coinsSeq | ¬PhaseGoodAllPhases eV G n_param ε (DOf mid) α zOf g₀ d_cap R_ph
        (fun ph ↦ coinsSeq ph mid) st₀}).toReal ≤
      (R_ph : ℝ) * (t : ℝ) / (n_param : ℝ) ^ 5 := by
  intro t
  have hsingle_marg :
      (singlePhaseGridCoinsPMF n_V K_z t n_param L_D ε DOf zOf).map (fun tbl ↦ tbl mid) =
        phaseCoinsPMF n_V K_z t n_param ε (DOf mid) zOf := by
    dsimp only [singlePhaseGridCoinsPMF]
    rw [PMF.map_comp]
    have hfun : (fun tbl : Fin L_D → PhaseCoins n_V K_z t ↦
        if h : mid < L_D then tbl ⟨mid, h⟩ else fun _ _ ↦ (fun _ ↦ false, fun _ ↦ false)) =
        fun tbl ↦ tbl ⟨mid, hmid⟩ := funext fun _ ↦ dite_eq_left hmid
    exact (congrArg (PMF.map · _) hfun).trans
      (Cslib.Probability.PMF.pi_map_eval _ (⟨mid, hmid⟩ : Fin L_D))
  induction R_ph with
  | zero =>
    dsimp only [iterPhasesGridCoinsPMF, snocPMF]
    rw [PMF.toOuterMeasure_pure_apply]
    simp [phaseGoodAllPhases_zero]
  | succ r ih =>
    dsimp only [iterPhasesGridCoinsPMF, snocPMF]
    have hbind := toOuterMeasure_bind_failure_toReal_le
      (snocPMF (singlePhaseGridCoinsPMF n_V K_z t n_param L_D ε DOf zOf) r)
      (fun pref ↦ (singlePhaseGridCoinsPMF n_V K_z t n_param L_D ε DOf zOf).map
        fun last ↦ snocConst pref last)
      {pref | PhaseGoodAllPhases eV G n_param ε (DOf mid) α zOf g₀ d_cap r
        (fun ph ↦ pref ph mid) st₀}
      {coinsSeq | ¬PhaseGoodAllPhases eV G n_param ε (DOf mid) α zOf g₀ d_cap (r + 1)
        (fun ph ↦ coinsSeq ph mid) st₀}
      (error := (t : ℝ) / (n_param : ℝ) ^ 5) (by positivity)
      (fun pref _ hpref ↦ by
        simp only [Set.mem_ofPred_eq] at hpref
        rw [PMF.toOuterMeasure_map_apply]
        set st' := algMPCIterPhasesDet eV G n_param ε (DOf mid) α zOf g₀ r
          (fun ph ↦ pref ph mid) st₀
        set F₁ := frozenLeft G st'.curS st'.curT (DOf mid / (2 * zOf g₀)) α
        set F₂ := frozenRight G st'.curS st'.curT (DOf mid * zOf g₀ / 2) α
        have hsub : (fun last ↦ snocConst pref last) ⁻¹'
            {coinsSeq | ¬PhaseGoodAllPhases eV G n_param ε (DOf mid) α zOf g₀ d_cap (r + 1)
              (fun ph ↦ coinsSeq ph mid) st₀} ⊆
            (fun tbl : ℕ → PhaseCoins n_V K_z t ↦ tbl mid) ⁻¹'
              {c | ¬PhaseGoodMaxDeg eV st'.curS st'.curT F₁ F₂
                (fun s ↦ sampledByCoins eV G (c g₀ s).1)
                (fun s ↦ sampledByCoins eV G (c g₀ s).2) d_cap} := by
          intro last hbad hgood
          apply hbad
          dsimp only
          rw [phaseGoodAllPhases_succ]
          have hp : (fun j : Fin r ↦ snocConst pref last ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ mid) =
              fun j ↦ pref j mid := funext fun j ↦ by
            dsimp only [snocConst]; rw [dite_eq_left j.isLt]
          have hl : snocConst pref last ⟨r, Nat.lt_succ_self r⟩ mid = last mid := by
            dsimp only [snocConst]; rw [dite_eq_right (Nat.lt_irrefl r)]
          rw [hp, hl]
          exact ⟨hpref, hgood⟩
        have hcard_le : st'.curS.card + st'.curT.card ≤ n_param := by
          have h1 := Finset.card_le_univ st'.curS
          have h2 := Finset.card_le_univ st'.curT
          omega
        refine (toOuterMeasure_toReal_mono_set _ hsub).trans ?_
        rw [← PMF.toOuterMeasure_map_apply, hsingle_marg]
        exact phaseGoodMaxDeg_bad_prob_le eV G st'.curS st'.curT hn hcard_le hε0 hε1 hD hα zOf g₀
          hz hd_cap)
    have hcompl :
        {pref : Fin r → ℕ → PhaseCoins n_V K_z t |
          PhaseGoodAllPhases eV G n_param ε (DOf mid) α zOf g₀ d_cap r
            (fun ph ↦ pref ph mid) st₀}ᶜ =
        {pref : Fin r → ℕ → PhaseCoins n_V K_z t |
          ¬PhaseGoodAllPhases eV G n_param ε (DOf mid) α zOf g₀ d_cap r
            (fun ph ↦ pref ph mid) st₀} := rfl
    rw [hcompl] at hbind
    calc _ ≤ _ + (t : ℝ) / (n_param : ℝ) ^ 5 := hbind
      _ ≤ (r : ℝ) * (t : ℝ) / (n_param : ℝ) ^ 5 + (t : ℝ) / (n_param : ℝ) ^ 5 :=
          add_le_add ih le_rfl
      _ = ((r + 1 : ℕ) : ℝ) * (t : ℝ) / (n_param : ℝ) ^ 5 := by push_cast; ring

/-- Per-step failure bound for `BSStepGood` at any `mid < L_D` with
`0 < DOf mid ≤ density G Sstar Tstar / (1 + ε)^2`. -/
theorem bsStepGood_fail_prob_le {V : Type*} [Fintype V] [DecidableEq V]
    {n_V K_z n_param L_D : ℕ} (eV : V ≃ Fin n_V) (G : Digraph V)
    {Sstar Tstar : Finset V} (hstar : IsDensestSubgraph G Sstar Tstar)
    (hn : 2 ≤ n_param) (hn_eq : n_param = 2 * Fintype.card V)
    {ε δ α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hα_ge : mpcAlphaRepaired n_param ε δ ≤ α) (hα1 : 1 ≤ α)
    (hbig : 4 / ε ≤ mpcGamma n_param ε δ)
    (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ) (gStar : Fin K_z)
    (hz_low : ratio Sstar Tstar / (1 + ε) ≤ zOf gStar) (hz_high : zOf gStar ≤ ratio Sstar Tstar)
    {mid : ℕ} (hmid : mid < L_D) (hD_pos : 0 < DOf mid)
    (hD_high : DOf mid ≤ density G Sstar Tstar / (1 + ε) ^ 2)
    {d_cap : ℕ} (hd_cap : mpcSteps n_param ε δ *
      ⌈36 * Real.log (n_param : ℝ) / ε ^ 2 * α⌉₊ ≤ d_cap) :
    let t := mpcSteps n_param ε δ
    let R_ph := mpcNumPhases n_param ε δ
    ((iterPhasesGridCoinsPMF n_V K_z t n_param L_D R_ph ε DOf zOf).toOuterMeasure
      {coinsSeq | ¬BSStepGood eV G n_param ε α DOf zOf gStar d_cap coinsSeq mid}).toReal ≤
      (R_ph : ℝ) * (t : ℝ) / (n_param : ℝ) ^ 2 + (R_ph : ℝ) * (t : ℝ) / (n_param : ℝ) ^ 5 := by
  intro t R_ph
  have hcard_pos : 0 < Fintype.card V := by
    have := hstar.left_nonempty.card_pos
    exact lt_of_lt_of_le this (Finset.card_le_univ Sstar)
  have hz_pos : 0 < zOf gStar := by
    have hrat : 0 < ratio Sstar Tstar := by
      rw [ratio_eq]
      have h1 : (0 : ℝ) < Sstar.card := Nat.cast_pos.mpr hstar.left_nonempty.card_pos
      have h2 : (0 : ℝ) < Tstar.card := Nat.cast_pos.mpr hstar.right_nonempty.card_pos
      positivity
    have : 0 < ratio Sstar Tstar / (1 + ε) := by positivity
    linarith
  set ev1 : Set (Fin R_ph → ℕ → PhaseCoins n_V K_z t) :=
    {cs | ¬PhaseGoodAllPhases eV G n_param ε (DOf mid) α zOf gStar d_cap R_ph
      (fun ph ↦ cs ph mid) ⟨Finset.univ, Finset.univ, none⟩}
  set ev2 : Set (Fin R_ph → ℕ → PhaseCoins n_V K_z t) :=
    {cs | ¬∃ S' T',
      (algMPCIterPhasesDet eV G n_param ε (DOf mid) α zOf gStar R_ph
        (fun ph ↦ cs ph mid) ⟨Finset.univ, Finset.univ, none⟩).potential = some (S', T') ∧
      S'.Nonempty ∧ T'.Nonempty ∧ DOf mid / (2 * (1 + ε) ^ 2) ≤ density G S' T'}
  have hsub : {cs | ¬BSStepGood eV G n_param ε α DOf zOf gStar d_cap cs mid} ⊆ ev1 ∪ ev2 := by
    intro cs hcs
    simp only [Set.mem_ofPred_eq] at hcs
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    dsimp only [ev1, ev2] at hnot
    simp only [Set.mem_ofPred_eq] at hnot
    push Not at hnot
    exact hcs (bsStepGood_intro hnot.1 hnot.2)
  have hb1 : ((iterPhasesGridCoinsPMF n_V K_z t n_param L_D R_ph ε DOf zOf).toOuterMeasure
      ev1).toReal ≤ (R_ph : ℝ) * (t : ℝ) / (n_param : ℝ) ^ 5 :=
    phaseGoodAllPhases_fail_prob_le eV G hn (by omega) hε0 hε1 hα1 DOf zOf gStar hz_pos hmid
      hD_pos hd_cap ⟨Finset.univ, Finset.univ, none⟩
  have hb2 : ((iterPhasesGridCoinsPMF n_V K_z t n_param L_D R_ph ε DOf zOf).toOuterMeasure
      ev2).toReal ≤ (R_ph : ℝ) * (t : ℝ) / (n_param : ℝ) ^ 2 := by
    set goalSet : Set (MPCPhaseState V) :=
      {st | ∃ S' T', st.potential = some (S', T') ∧ S'.Nonempty ∧ T'.Nonempty ∧
        DOf mid / (2 * (1 + ε) ^ 2) ≤ density G S' T'}
    have hev2_eq : ev2 =
        (fun cs : Fin R_ph → ℕ → PhaseCoins n_V K_z t ↦
          algMPCIterPhasesDet eV G n_param ε (DOf mid) α zOf gStar R_ph
            (fun ph ↦ cs ph mid) ⟨Finset.univ, Finset.univ, none⟩) ⁻¹' goalSetᶜ := rfl
    rw [hev2_eq, ← PMF.toOuterMeasure_map_apply,
      iterPhasesGridCoinsPMF_map_eq_algMPCIterPhases eV G ε δ α DOf zOf gStar hmid]
    have hgood := algMPCIterPhases_density_ge G hstar (Finset.subset_univ Sstar)
      (Finset.subset_univ Tstar) hn (by simp; omega) (by simp; omega) (by simp; omega)
      hε0 hε1 hδ0 hα_ge hbig hD_pos hD_high hz_low hz_high
    have hadd := toOuterMeasure_toReal_add_compl
      (algMPCIterPhases G n_param ε δ (DOf mid) (zOf gStar) α R_ph ⟨Finset.univ, Finset.univ, none⟩)
      goalSet
    linarith
  have hu :=
    (toOuterMeasure_toReal_mono_set (iterPhasesGridCoinsPMF n_V K_z t n_param L_D R_ph ε DOf zOf)
      hsub).trans
      (toOuterMeasure_union_toReal_le (iterPhasesGridCoinsPMF n_V K_z t n_param L_D R_ph ε DOf zOf)
        ev1 ev2)
  linarith

/-- Total failure probability of `BSAllStepsGood` across `K_bs` adaptive binary-search steps under
`bsAllCoinsPMF` is at most `K_bs * (R_ph * t / n² + R_ph * t / n⁵)`. -/
theorem bsAllStepsGood_fail_prob_le {V : Type*} [Fintype V] [DecidableEq V]
    {N S H B D_key n_V E_cap K_z b d_cap M_cap k n_param L_D K_bs : ℕ}
    (eV : V ≃ Fin n_V) (hN_pos : 0 < N) (hd_cap : 1 ≤ d_cap)
    (G : Digraph V) {Sstar Tstar : Finset V} (hstar : IsDensestSubgraph G Sstar Tstar)
    (hn : 2 ≤ n_param) (hn_eq : n_param = 2 * Fintype.card V)
    {ε δ α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hα_ge : mpcAlphaRepaired n_param ε δ ≤ α) (hα1 : 1 ≤ α)
    (hbig : 4 / ε ≤ mpcGamma n_param ε δ)
    (DOf : ℕ → ℝ) (zOf : Fin K_z → ℝ)
    (hD_pos : ∀ j, 0 < DOf j) (hD_mono : ∀ x y, x ≤ y → DOf x ≤ DOf y)
    (jStar : ℕ) (gStar : Fin K_z) (hjL : jStar < L_D)
    (hD_high : DOf jStar ≤ density G Sstar Tstar / (1 + ε) ^ 2)
    (hz_low : ratio Sstar Tstar / (1 + ε) ≤ zOf gStar) (hz_high : zOf gStar ≤ ratio Sstar Tstar)
    (hd_cap_ge : mpcSteps n_param ε δ *
      ⌈36 * Real.log (n_param : ℝ) / ε ^ 2 * α⌉₊ ≤ d_cap)
    (initRaw : Fin N → List ℕ) :
    let t := mpcSteps n_param ε δ
    let R_ph := mpcNumPhases n_param ε δ
    ((bsAllCoinsPMF n_V K_z t n_param L_D R_ph K_bs ε DOf zOf).toOuterMeasure
      {coinsAll | ¬BSAllStepsGood (N := N) (S := S) eV hN_pos H B D_key E_cap b d_cap M_cap k
        n_param L_D hd_cap G ε α DOf zOf jStar gStar initRaw K_bs coinsAll}).toReal ≤
      (K_bs : ℝ) * ((R_ph : ℝ) * (t : ℝ) / (n_param : ℝ) ^ 2 +
        (R_ph : ℝ) * (t : ℝ) / (n_param : ℝ) ^ 5) := by
  intro t R_ph
  set err : ℝ := (R_ph : ℝ) * (t : ℝ) / (n_param : ℝ) ^ 2 +
    (R_ph : ℝ) * (t : ℝ) / (n_param : ℝ) ^ 5
  induction K_bs with
  | zero =>
    dsimp only [bsAllCoinsPMF, snocPMF]
    rw [PMF.toOuterMeasure_pure_apply]
    simp [bsAllStepsGood_zero]
  | succ s ih =>
    dsimp only [bsAllCoinsPMF, snocPMF]
    have hbind := toOuterMeasure_bind_failure_toReal_le
      (snocPMF (iterPhasesGridCoinsPMF n_V K_z t n_param L_D R_ph ε DOf zOf) s)
      (fun pref ↦ (iterPhasesGridCoinsPMF n_V K_z t n_param L_D R_ph ε DOf zOf).map
        fun last ↦ snocConst pref last)
      {pref | BSAllStepsGood (N := N) (S := S) eV hN_pos H B D_key E_cap b d_cap M_cap k
        n_param L_D hd_cap G ε α DOf zOf jStar gStar initRaw s pref}
      {coinsAll | ¬BSAllStepsGood (N := N) (S := S) eV hN_pos H B D_key E_cap b d_cap M_cap k
        n_param L_D hd_cap G ε α DOf zOf jStar gStar initRaw (s + 1) coinsAll}
      (error := err) (by positivity)
      (fun pref _ hpref ↦ by
        simp only [Set.mem_ofPred_eq] at hpref
        rw [PMF.toOuterMeasure_map_apply]
        set iv := bsTraceInterval (N := N) (S := S) eV hN_pos H B D_key E_cap K_z b t d_cap M_cap
          k n_param R_ph L_D hd_cap ε α DOf zOf initRaw s pref
        set mid := (iv.1 + iv.2) / 2
        by_cases hcond : iv.1 < iv.2 ∧ mid ≤ jStar
        · have hsub : (fun last ↦ snocConst pref last) ⁻¹'
              {coinsAll | ¬BSAllStepsGood (N := N) (S := S) eV hN_pos H B D_key E_cap b d_cap
                M_cap k n_param L_D hd_cap G ε α DOf zOf jStar gStar initRaw (s + 1) coinsAll} ⊆
              {cs | ¬BSStepGood eV G n_param ε α DOf zOf gStar d_cap cs mid} := by
            intro last hbad hgood
            apply hbad
            dsimp only
            rw [bsAllStepsGood_succ]
            have hp : (fun j : Fin s ↦ snocConst pref last ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
                pref := funext fun j ↦ by
              dsimp only [snocConst]; rw [dite_eq_left j.isLt]
            have hl : snocConst pref last ⟨s, Nat.lt_succ_self s⟩ = last := by
              dsimp only [snocConst]; rw [dite_eq_right (Nat.lt_irrefl s)]
            rw [hp, hl]
            exact ⟨hpref, fun _ _ ↦ hgood⟩
          refine (toOuterMeasure_toReal_mono_set _ hsub).trans ?_
          exact bsStepGood_fail_prob_le eV G hstar hn hn_eq hε0 hε1 hδ0 hα_ge hα1 hbig DOf zOf
            gStar hz_low hz_high (lt_of_le_of_lt hcond.2 hjL) (hD_pos mid)
            ((hD_mono mid jStar hcond.2).trans hD_high) hd_cap_ge
        · have hempty : (fun last ↦ snocConst pref last) ⁻¹'
              {coinsAll | ¬BSAllStepsGood (N := N) (S := S) eV hN_pos H B D_key E_cap b d_cap
                M_cap k n_param L_D hd_cap G ε α DOf zOf jStar gStar initRaw (s + 1) coinsAll} =
              ∅ := by
            ext last
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
              not_not]
            rw [bsAllStepsGood_succ]
            have hp : (fun j : Fin s ↦ snocConst pref last ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
                pref := funext fun j ↦ by
              dsimp only [snocConst]; rw [dite_eq_left j.isLt]
            rw [hp]
            exact ⟨hpref, fun h1 h2 ↦ False.elim (hcond ⟨h1, h2⟩)⟩
          rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
          positivity)
    have hcompl :
        {pref : Fin s → Fin R_ph → ℕ → PhaseCoins n_V K_z t |
          BSAllStepsGood (N := N) (S := S) eV hN_pos H B D_key E_cap b d_cap M_cap k
            n_param L_D hd_cap G ε α DOf zOf jStar gStar initRaw s pref}ᶜ =
        {pref : Fin s → Fin R_ph → ℕ → PhaseCoins n_V K_z t |
          ¬BSAllStepsGood (N := N) (S := S) eV hN_pos H B D_key E_cap b d_cap M_cap k
            n_param L_D hd_cap G ε α DOf zOf jStar gStar initRaw s pref} := rfl
    rw [hcompl] at hbind
    calc _ ≤ _ + err := hbind
      _ ≤ (s : ℝ) * err + err := add_le_add ih le_rfl
      _ = ((s + 1 : ℕ) : ℝ) * err := by push_cast; ring

end MaxDegAndFailureBounds

end Papers.arxiv_2509_21729

end

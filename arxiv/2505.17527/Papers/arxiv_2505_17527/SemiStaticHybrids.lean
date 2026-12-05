module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangsu Lee, "Adaptively Secure Distributed
   Broadcast Encryption with Linear-Size Public Parameters", arXiv:2505.17527,
   https://arxiv.org/abs/2505.17527. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17527.Construction
public import CslibFrontier.Crypto.Game
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hybrid Games and Indistinguishability Lemmas for `DBE_SS` (Section 5.1)

This module defines the dual-system hybrid sequence `G_0, G_1, G_2 = H_{0,0}, H_{0,1}, ...,
H_{2L,0} = G_3, G_4, G_5` for the semi-static security proof of `DBE_SS` (`main.tex:794-1035`) and
proves the first three lemmas:

* Lemma `lem:dbe-ss-g0-g1` (`ssGame0_eq_ssGame1`): exact equality `G_0 = G_1`, together with
  `lem_g0_g1_sign_counterexample` documenting the missing inverse on `U_{j+i}` at `main.tex:908`.
* Lemma `lem:dbe-ss-g1-g2` (`sdReduction`, `advantage_ssGame1_ssGame2_eq_sdAdvantage`,
  `ssGame2_eq_chSF_of_nonempty`): exact reduction from `G_1 → G_2` to the SD assumption and CRT
  justification of `CH-SF`.
* Lemma `lem:dbe-ss-h1-h2` (`ssHybrid1_eq_ssHybrid0_succ`): exact equality `H_{η,1} = H_{η+1,0}`.

## Main definitions

* `Papers.arxiv_2505_17527.dbeSSSimCore`: shared `G_1`-style simulator body.
* `Papers.arxiv_2505_17527.ssGame0` through `ssGame5`, `ssHybrid0`, `ssHybrid1`: the hybrid
  security games (`main.tex:822-865`).
* `Papers.arxiv_2505_17527.sdReduction`: explicit SD reduction (`lem:dbe-ss-g1-g2`).
* `Papers.arxiv_2505_17527.ssGame2CHSF`: explicit `CH-SF` variant of `G_2`.

## Main results

* `Papers.arxiv_2505_17527.ssGame0_eq_ssGame1`, `lem_g0_g1_sign_counterexample`.
* `Papers.arxiv_2505_17527.advantage_ssGame1_ssGame2_eq_sdAdvantage`,
  `ssGame2_eq_chSF_of_nonempty`.
* `Papers.arxiv_2505_17527.ssHybrid0_zero`, `ssHybrid1_eq_ssHybrid0_succ`.
-/

public section

namespace Papers.arxiv_2505_17527

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Shared Probabilistic & Group Helpers -/

/-- Congruence for `PMF.bind` restricted to `μ.support`. -/
theorem pmf_bind_congr_support {α β : Type*} (μ : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · simp [show μ a = 0 by simpa [PMF.mem_support_iff] using ha]

/-- Generalized bad-event lemma: if two game families agree up to `ε` whenever `good a` holds,
their mixtures over `μ` have advantage at most `Pr[¬ good a] + ε`. -/
theorem advantage_bind_le_bad_add {α : Type*} (μ : PMF α) (good : α → Prop)
    [DecidablePred good] (g1 g2 : α → Game) (ε : ℝ≥0)
    (hgood : ∀ a, good a → Game.advantage (g1 a) (g2 a) ≤ ε) :
    Game.advantage (μ.bind g1) (μ.bind g2) ≤
      Game.succProbability (μ.bind fun a ↦ PMF.pure (decide (¬ good a))) + ε := by
  let g1' : α → Game := fun a ↦ if good a then g1 a else g2 a
  have h1 : Game.advantage (μ.bind g1) (μ.bind g1') ≤
      Game.succProbability (μ.bind fun a ↦ PMF.pure (decide (¬ good a))) := by
    refine Game.advantage_bind_le_succProbability_bind μ g1 g1'
      (fun a ↦ PMF.pure (decide (¬ good a))) fun a ↦ ?_
    dsimp only [g1']
    by_cases ha : good a
    · simp [ha]
    · simp only [ha, ↓reduceIte, not_false_eq_true, decide_true, PMF.pure_apply]
      exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
  have h2 : Game.advantage (μ.bind g1') (μ.bind g2) ≤ ε := by
    refine Game.advantage_bind_le_nnreal μ g1' g2 fun a ↦ ?_
    dsimp only [g1']
    by_cases ha : good a
    · simp only [ha, ↓reduceIte]; exact hgood a ha
    · simp only [ha, ↓reduceIte, Game.advantage_self, zero_le]
  exact (Game.advantage_triangle _ (μ.bind g1') _).trans (add_le_add h1 h2)

/-- Success probability of a uniform indicator over a finite type equals `|filter| / |α|`. -/
theorem succProbability_uniform_decide {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] :
    Game.succProbability ((PMF.uniformOfFintype α).bind fun a ↦ PMF.pure (decide (P a))) =
      ((Finset.univ.filter P).card : ℝ≥0) / (Fintype.card α : ℝ≥0) := by
  apply NNReal.eq
  rw [Game.coe_succProbability, PMF.bind_apply, tsum_fintype]
  have hsum : (∑ a : α, (PMF.uniformOfFintype α) a * (PMF.pure (decide (P a))) true) =
      ((Finset.univ.filter P).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : P a <;> simp [ha, PMF.uniformOfFintype_apply, PMF.pure_apply]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, div_eq_mul_inv]

/-- Pushing `BG.uniformZN` through `BG.crt₂` yields the uniform distribution on `ZMod BG.p₂`. -/
theorem map_crt₂_uniformZN (BG : CompositeBilinearGroup) :
    BG.uniformZN.map BG.crt₂ = PMF.uniformOfFintype (ZMod BG.p₂) := by
  rw [PMF.map, BG.uniformZN_bind_crt]
  simp only [Function.comp_def, BG.crt₂_crtEquiv_symm, PMF.bind_const, PMF.bind_pure]

/-- Helper: `BG.gpow (BG.g₂ ^ a.val) b = BG.g₂ ^ (a * BG.crt₂ b).val`. -/
theorem gpow_pow_g₂ (BG : CompositeBilinearGroup) (a : ZMod BG.p₂) (b : ZMod BG.N) :
    BG.gpow (BG.g₂ ^ a.val) b = BG.g₂ ^ (a * BG.crt₂ b).val := by
  have hg2p : BG.g₂ ^ BG.p₂ = 1 := by rw [← BG.orderOf_g₂, pow_orderOf_eq_one]
  have hmem : BG.g₂ ^ a.val ∈ BG.Gp₂ := Subgroup.pow_mem BG.Gp₂ BG.g₂_mem_Gp₂ _
  rw [BG.gpow_eq_pow_crt₂ hmem, ← CompositeBilinearGroup.pow_zmod_mul hg2p]

/-- Helper: `BG.g₂ ^ a.val * BG.g₂ ^ b.val = BG.g₂ ^ (a + b).val`. -/
theorem pow_g₂_mul_pow_g₂ (BG : CompositeBilinearGroup) (a b : ZMod BG.p₂) :
    BG.g₂ ^ a.val * BG.g₂ ^ b.val = BG.g₂ ^ (a + b).val := by
  have hg2p : BG.g₂ ^ BG.p₂ = 1 := by rw [← BG.orderOf_g₂, pow_orderOf_eq_one]
  exact (CompositeBilinearGroup.pow_zmod_add hg2p a b).symm

/-- Helper: `BG.e (x₁ * BG.g₂ ^ c₂.val) (u₁ * BG.g₂ ^ d₂.val * y₃)` for `x₁, u₁ ∈ G_{p₁}` and
`y₃ ∈ G_{p₃}`. -/
theorem pairing_g₁_g₂_g₃ (BG : CompositeBilinearGroup) {x₁ u₁ y₃ : BG.G}
    (hx₁ : x₁ ∈ BG.Gp₁) (hu₁ : u₁ ∈ BG.Gp₁) (hy₃ : y₃ ∈ BG.Gp₃) (c₂ d₂ : ZMod BG.p₂) :
    BG.e (x₁ * BG.g₂ ^ c₂.val) (u₁ * BG.g₂ ^ d₂.val * y₃) =
      BG.e x₁ u₁ * BG.e BG.g₂ BG.g₂ ^ (c₂ * d₂).val := by
  have hc₂ : BG.g₂ ^ c₂.val ∈ BG.Gp₂ := Subgroup.pow_mem BG.Gp₂ BG.g₂_mem_Gp₂ _
  have hd₂ : BG.g₂ ^ d₂.val ∈ BG.Gp₂ := Subgroup.pow_mem BG.Gp₂ BG.g₂_mem_Gp₂ _
  have he2 : BG.e BG.g₂ BG.g₂ ^ BG.p₂ = 1 := by rw [← BG.orderOf_e_g₂, pow_orderOf_eq_one]
  simp only [map_mul, MonoidHom.mul_apply, BG.pairing_orthogonal_p₁_p₂ hx₁ hd₂,
    BG.pairing_orthogonal_p₁_p₃ hx₁ hy₃, BG.pairing_orthogonal_p₂_p₁ hc₂ hu₁,
    BG.pairing_orthogonal_p₂_p₃ hc₂ hy₃, mul_one, one_mul]
  rw [map_pow, map_pow, MonoidHom.pow_apply, CompositeBilinearGroup.pow_zmod_mul he2]

/-! ### Shared Simulator Body and Hybrid Games (`main.tex:794-865`) -/

/-- Shared `G_1`-style simulator body used across `G_1`, `G_2`, `H_{η,0}`, `H_{η,1}`, `G_3`,
`G_4`, `G_5`, and the SD / GSD reductions (`main.tex:893-928`). -/
@[expose] noncomputable def dbeSSSimCore (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H))
    (α : ZMod BG.N) (UL : Fin (2 * L) → BG.G) (seed : H.Seed) (C₁ : BG.G)
    (ck₀Dist : PMF (BitString secParam)) : Game :=
  let pp := mkDBESSPublicParams BG hL H α UL seed
  A.init.bind fun ⟨Stilde, st₁⟩ ↦
  (sampleFin (fun _ : Fin L ↦ BG.uniformZN)).bind fun γ' ↦
  (sampleFin (fun _ : Fin L ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃))).bind fun Y' ↦
  let upks : Fin L → DBESSUserPublicKey BG L := fun i ↦
    { V := BG.gpow BG.g₁ (γ' i) * (pp.A i)⁻¹
      Vk := fun k ↦
        if k = Fin.rev i then none
        else some (BG.gpow (UL (lowerIdx k)) (γ' i) * (UL (shiftIdx i k))⁻¹ * Y' i k) }
  (A.challenge st₁ pp (fun j ↦ if j ∈ Stilde then some (upks j) else none)).bind fun ⟨Sstar, st₂⟩ ↦
  if Sstar ⊆ Stilde then
    let ch : DBESSCiphertextHeader BG :=
      { C₁ := C₁, C₂ := BG.gpow C₁ (∑ j ∈ Sstar, γ' j) }
    ck₀Dist.bind fun ck₀ ↦
    (PMF.uniformOfFintype (BitString secParam)).bind fun ck₁ ↦
    (PMF.uniformOfFintype Bool).bind fun μ ↦
    (A.guess st₂ ch (if μ then ck₁ else ck₀)).map fun μ' ↦ (μ == μ')
  else
    PMF.uniformOfFintype Bool

/-- Expansion of `dbeSSSimCore` as nested binds. -/
theorem dbeSSSimCore_eq_bind (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H))
    (α : ZMod BG.N) (UL : Fin (2 * L) → BG.G) (seed : H.Seed) (C₁ : BG.G)
    (ck₀Dist : PMF (BitString secParam)) :
    dbeSSSimCore BG hL H A α UL seed C₁ ck₀Dist =
      let pp := mkDBESSPublicParams BG hL H α UL seed
      A.init.bind fun ⟨Stilde, st₁⟩ ↦
      (sampleFin (fun _ : Fin L ↦ BG.uniformZN)).bind fun γ' ↦
      (sampleFin (fun _ : Fin L ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃))).bind fun Y' ↦
      let upks : Fin L → DBESSUserPublicKey BG L := fun i ↦
        { V := BG.gpow BG.g₁ (γ' i) * (pp.A i)⁻¹
          Vk := fun k ↦
            if k = Fin.rev i then none
            else some (BG.gpow (UL (lowerIdx k)) (γ' i) * (UL (shiftIdx i k))⁻¹ * Y' i k) }
      (A.challenge st₁ pp (fun j ↦ if j ∈ Stilde then some (upks j) else none)).bind
        fun ⟨Sstar, st₂⟩ ↦
      if Sstar ⊆ Stilde then
        let ch : DBESSCiphertextHeader BG :=
          { C₁ := C₁, C₂ := BG.gpow C₁ (∑ j ∈ Sstar, γ' j) }
        ck₀Dist.bind fun ck₀ ↦
        (PMF.uniformOfFintype (BitString secParam)).bind fun ck₁ ↦
        (PMF.uniformOfFintype Bool).bind fun μ ↦
        (A.guess st₂ ch (if μ then ck₁ else ck₀)).map fun μ' ↦ (μ == μ')
      else
        PMF.uniformOfFintype Bool :=
  rfl

/-- `dbeSSSimCore` depends on `UL (omittedIdx hL)` ONLY through `BG.e BG.g₁ (UL (omittedIdx hL))`
(inside `pp.Omega`), and depends on `α` ONLY through `BG.crt₁ α` (inside `pp.A`). -/
theorem dbeSSSimCore_congr (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H))
    {α₁ α₂ : ZMod BG.N} (hα : BG.crt₁ α₁ = BG.crt₁ α₂)
    {UL₁ UL₂ : Fin (2 * L) → BG.G}
    (hU : ∀ m : Fin (2 * L), m.val ≠ L → UL₁ m = UL₂ m)
    (hOm : BG.e BG.g₁ (UL₁ (omittedIdx hL)) = BG.e BG.g₁ (UL₂ (omittedIdx hL)))
    (seed : H.Seed) (C₁ : BG.G) (ck₀Dist : PMF (BitString secParam)) :
    dbeSSSimCore BG hL H A α₁ UL₁ seed C₁ ck₀Dist =
      dbeSSSimCore BG hL H A α₂ UL₂ seed C₁ ck₀Dist := by
  have hpp : mkDBESSPublicParams BG hL H α₁ UL₁ seed =
      mkDBESSPublicParams BG hL H α₂ UL₂ seed :=
    mkDBESSPublicParams_congr BG hL H hα hU hOm seed
  dsimp only [dbeSSSimCore]
  congr 1; funext ⟨Stilde, st₁⟩
  congr 1; funext γ'
  congr 1; funext Y'
  have hchal :
      A.challenge st₁ (mkDBESSPublicParams BG hL H α₁ UL₁ seed)
        (fun j ↦ if j ∈ Stilde then some
          { V := BG.gpow BG.g₁ (γ' j) * ((mkDBESSPublicParams BG hL H α₁ UL₁ seed).A j)⁻¹
            Vk := fun k ↦ if k = Fin.rev j then none else
              some (BG.gpow (UL₁ (lowerIdx k)) (γ' j) * (UL₁ (shiftIdx j k))⁻¹ * Y' j k) }
        else none) =
      A.challenge st₁ (mkDBESSPublicParams BG hL H α₂ UL₂ seed)
        (fun j ↦ if j ∈ Stilde then some
          { V := BG.gpow BG.g₁ (γ' j) * ((mkDBESSPublicParams BG hL H α₂ UL₂ seed).A j)⁻¹
            Vk := fun k ↦ if k = Fin.rev j then none else
              some (BG.gpow (UL₂ (lowerIdx k)) (γ' j) * (UL₂ (shiftIdx j k))⁻¹ * Y' j k) }
        else none) := by
    have hupks :
        (fun j : Fin L ↦ if j ∈ Stilde then some
          ({ V := BG.gpow BG.g₁ (γ' j) * ((mkDBESSPublicParams BG hL H α₁ UL₁ seed).A j)⁻¹
             Vk := fun k ↦ if k = Fin.rev j then none else
               some (BG.gpow (UL₁ (lowerIdx k)) (γ' j) * (UL₁ (shiftIdx j k))⁻¹ * Y' j k) } :
            DBESSUserPublicKey BG L)
        else none) =
        (fun j : Fin L ↦ if j ∈ Stilde then some
          ({ V := BG.gpow BG.g₁ (γ' j) * ((mkDBESSPublicParams BG hL H α₂ UL₂ seed).A j)⁻¹
             Vk := fun k ↦ if k = Fin.rev j then none else
               some (BG.gpow (UL₂ (lowerIdx k)) (γ' j) * (UL₂ (shiftIdx j k))⁻¹ * Y' j k) } :
            DBESSUserPublicKey BG L)
        else none) := by
      funext j
      by_cases hj : j ∈ Stilde
      · simp only [hj, ↓reduceIte]
        congr 1
        rw [hpp]
        congr 1
        funext k
        split_ifs with hk
        · rfl
        · rw [hU (lowerIdx k) (lowerIdx_ne_L k), hU (shiftIdx j k) (shiftIdx_ne_L hk)]
      · simp only [hj, ↓reduceIte]
    exact congrArg₂ (A.challenge st₁) hpp hupks
  rw [hchal]

/-- **Game `G_0`** (`main.tex:827-830`): the original semi-static security game for `DBE_SS`. -/
@[expose] noncomputable def ssGame0 (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) : Game :=
  semiStaticGame (dbeSS BG L hL H) A

/-- **Game `G_1`** (`main.tex:832-836`): reparametrizes `γ_i = γ'_i - α^i` and computes
`CK₀* = H(e(g^t, U_{L+1}))`. -/
@[expose] noncomputable def ssGame1 (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) : Game :=
  BG.uniformZN.bind fun α ↦
  BG.uniformGp₁.bind fun u ↦
  (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
  (PMF.uniformOfFintype H.Seed).bind fun seed ↦
  BG.uniformGp₁.bind fun X₁ ↦
  let UL : Fin (2 * L) → BG.G := fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m
  dbeSSSimCore BG hL H A α UL seed X₁ (PMF.pure (H.hash seed (BG.e X₁ (UL (omittedIdx hL)))))

/-- **Game `G_2`** (`main.tex:838-839, 950-952`): changes the challenge ciphertext header to
semi-functional `C₁* = X₁ R₁`, `C₂* = (C₁*)^{∑_{j ∈ S*} γ'_j}`, `CK₀* = H(e(C₁*, U_{L+1}))`. -/
@[expose] noncomputable def ssGame2 (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) : Game :=
  BG.uniformZN.bind fun α ↦
  BG.uniformGp₁.bind fun u ↦
  (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
  (PMF.uniformOfFintype H.Seed).bind fun seed ↦
  BG.uniformGp₁.bind fun X₁ ↦
  BG.uniformGp₂.bind fun R₁ ↦
  let UL : Fin (2 * L) → BG.G := fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m
  let C₁ := X₁ * R₁
  dbeSSSimCore BG hL H A α UL seed C₁ (PMF.pure (H.hash seed (BG.e C₁ (UL (omittedIdx hL)))))

/-- **Game `H_{η, 0}`** (0-indexed `η ∈ {0, ..., 2L}`, matching 1-indexed `H_{η+1, 0}` in
`main.tex:846-854` with `H_{0,0} = G_2` and `H_{2L,0} = G_3`): `UL` carries `η` independent
rank-1 `G_{p₂}` terms `g₂^{∑_{j < η} r_j a_j^{m+1}}`. -/
@[expose] noncomputable def ssHybrid0 (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (η : ℕ) (A : SemiStaticAdversary (dbeSS BG L hL H)) : Game :=
  BG.uniformZN.bind fun α ↦
  BG.uniformGp₁.bind fun u ↦
  (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
  (PMF.uniformOfFintype H.Seed).bind fun seed ↦
  BG.uniformGp₁.bind fun X₁ ↦
  BG.uniformGp₂.bind fun R₁ ↦
  (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun r ↦
  (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
  let UL : Fin (2 * L) → BG.G := fun m ↦
    BG.gpow u (α ^ (m.val + 1)) * BG.g₂ ^ (∑ j : Fin η, r j * a j ^ (m.val + 1)).val * Y m
  let C₁ := X₁ * R₁
  dbeSSSimCore BG hL H A α UL seed C₁ (PMF.pure (H.hash seed (BG.e C₁ (UL (omittedIdx hL)))))

/-- **Game `H_{η, 1}`** (`main.tex:855-857, 1027-1031`): adds the `(η + 1)`-st `G_{p₂}` term
`g₂^{r_η (crt₂ α)^{m+1}}` to `UL`. -/
@[expose] noncomputable def ssHybrid1 (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (η : ℕ) (A : SemiStaticAdversary (dbeSS BG L hL H)) : Game :=
  BG.uniformZN.bind fun α ↦
  BG.uniformGp₁.bind fun u ↦
  (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
  (PMF.uniformOfFintype H.Seed).bind fun seed ↦
  BG.uniformGp₁.bind fun X₁ ↦
  BG.uniformGp₂.bind fun R₁ ↦
  (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun r ↦
  (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
  (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun rη ↦
  let UL : Fin (2 * L) → BG.G := fun m ↦
    BG.gpow u (α ^ (m.val + 1)) *
      BG.g₂ ^ (rη * BG.crt₂ α ^ (m.val + 1) + ∑ j : Fin η, r j * a j ^ (m.val + 1)).val * Y m
  let C₁ := X₁ * R₁
  dbeSSSimCore BG hL H A α UL seed C₁ (PMF.pure (H.hash seed (BG.e C₁ (UL (omittedIdx hL)))))

/-- **Game `G_3`** (`main.tex:841-850`): endpoint `H_{2L, 0}` with `2L` rank-1 `G_{p₂}` terms. -/
@[expose] noncomputable def ssGame3 (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) : Game :=
  ssHybrid0 BG hL H (2 * L) A

/-- **Game `G_4`** (`main.tex:859-860`): `UL` is fully semi-functional (`UL-SF`), with independent
uniform `G_{p₂}` exponents `δ_1, ..., δ_{2L} ← ZMod p₂`. -/
@[expose] noncomputable def ssGame4 (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) : Game :=
  BG.uniformZN.bind fun α ↦
  BG.uniformGp₁.bind fun u ↦
  (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
  (PMF.uniformOfFintype H.Seed).bind fun seed ↦
  BG.uniformGp₁.bind fun X₁ ↦
  BG.uniformGp₂.bind fun R₁ ↦
  (sampleFin (fun _ : Fin (2 * L) ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun δ ↦
  let UL : Fin (2 * L) → BG.G := fun m ↦
    BG.gpow u (α ^ (m.val + 1)) * BG.g₂ ^ (δ m).val * Y m
  let C₁ := X₁ * R₁
  dbeSSSimCore BG hL H A α UL seed C₁ (PMF.pure (H.hash seed (BG.e C₁ (UL (omittedIdx hL)))))

/-- **Game `G_5`** (`main.tex:862-864`): `CK₀*` is replaced by an independent uniform random key. -/
@[expose] noncomputable def ssGame5 (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) : Game :=
  BG.uniformZN.bind fun α ↦
  BG.uniformGp₁.bind fun u ↦
  (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
  (PMF.uniformOfFintype H.Seed).bind fun seed ↦
  BG.uniformGp₁.bind fun X₁ ↦
  BG.uniformGp₂.bind fun R₁ ↦
  (sampleFin (fun _ : Fin (2 * L) ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun δ ↦
  let UL : Fin (2 * L) → BG.G := fun m ↦
    BG.gpow u (α ^ (m.val + 1)) * BG.g₂ ^ (δ m).val * Y m
  let C₁ := X₁ * R₁
  dbeSSSimCore BG hL H A α UL seed C₁ (PMF.uniformOfFintype (BitString secParam))

/-- Expansion of `ssHybrid0` as nested random draws. -/
theorem ssHybrid0_eq_bind (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (η : ℕ) (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    ssHybrid0 BG hL H η A =
      BG.uniformZN.bind fun α ↦
      BG.uniformGp₁.bind fun u ↦
      (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
      (PMF.uniformOfFintype H.Seed).bind fun seed ↦
      BG.uniformGp₁.bind fun X₁ ↦
      BG.uniformGp₂.bind fun R₁ ↦
      (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun r ↦
      (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
      let UL : Fin (2 * L) → BG.G := fun m ↦
        BG.gpow u (α ^ (m.val + 1)) * BG.g₂ ^ (∑ j : Fin η, r j * a j ^ (m.val + 1)).val * Y m
      let C₁ := X₁ * R₁
      dbeSSSimCore BG hL H A α UL seed C₁ (PMF.pure (H.hash seed (BG.e C₁ (UL (omittedIdx hL))))) :=
  rfl

/-- Expansion of `ssHybrid1` as nested random draws. -/
theorem ssHybrid1_eq_bind (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (η : ℕ) (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    ssHybrid1 BG hL H η A =
      BG.uniformZN.bind fun α ↦
      BG.uniformGp₁.bind fun u ↦
      (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
      (PMF.uniformOfFintype H.Seed).bind fun seed ↦
      BG.uniformGp₁.bind fun X₁ ↦
      BG.uniformGp₂.bind fun R₁ ↦
      (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun r ↦
      (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
      (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun rη ↦
      let UL : Fin (2 * L) → BG.G := fun m ↦
        BG.gpow u (α ^ (m.val + 1)) *
          BG.g₂ ^ (rη * BG.crt₂ α ^ (m.val + 1) + ∑ j : Fin η, r j * a j ^ (m.val + 1)).val * Y m
      let C₁ := X₁ * R₁
      dbeSSSimCore BG hL H A α UL seed C₁ (PMF.pure (H.hash seed (BG.e C₁ (UL (omittedIdx hL))))) :=
  rfl

/-- Characterization of `ssGame3` as the endpoint hybrid `ssHybrid0 (2 * L)`. -/
theorem ssGame3_eq_ssHybrid0 (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    ssGame3 BG hL H A = ssHybrid0 BG hL H (2 * L) A :=
  rfl

/-- Expansion of `ssGame4` as nested random draws. -/
theorem ssGame4_eq_bind (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    ssGame4 BG hL H A =
      BG.uniformZN.bind fun α ↦
      BG.uniformGp₁.bind fun u ↦
      (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
      (PMF.uniformOfFintype H.Seed).bind fun seed ↦
      BG.uniformGp₁.bind fun X₁ ↦
      BG.uniformGp₂.bind fun R₁ ↦
      (sampleFin (fun _ : Fin (2 * L) ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun δ ↦
      let UL : Fin (2 * L) → BG.G := fun m ↦
        BG.gpow u (α ^ (m.val + 1)) * BG.g₂ ^ (δ m).val * Y m
      let C₁ := X₁ * R₁
      dbeSSSimCore BG hL H A α UL seed C₁ (PMF.pure (H.hash seed (BG.e C₁ (UL (omittedIdx hL))))) :=
  rfl

/-- Expansion of `ssGame5` as nested random draws. -/
theorem ssGame5_eq_bind (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    ssGame5 BG hL H A =
      BG.uniformZN.bind fun α ↦
      BG.uniformGp₁.bind fun u ↦
      (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
      (PMF.uniformOfFintype H.Seed).bind fun seed ↦
      BG.uniformGp₁.bind fun X₁ ↦
      BG.uniformGp₂.bind fun R₁ ↦
      (sampleFin (fun _ : Fin (2 * L) ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun δ ↦
      let UL : Fin (2 * L) → BG.G := fun m ↦
        BG.gpow u (α ^ (m.val + 1)) * BG.g₂ ^ (δ m).val * Y m
      let C₁ := X₁ * R₁
      dbeSSSimCore BG hL H A α UL seed C₁ (PMF.uniformOfFintype (BitString secParam)) :=
  rfl

/-- Endpoint identity `H_{0, 0} = G_2` (`main.tex:849`). -/
theorem ssHybrid0_zero (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    ssHybrid0 BG hL H 0 A = ssGame2 BG hL H A := by
  simp only [ssHybrid0, ssGame2, sampleFin_zero, PMF.pure_bind, Finset.univ_eq_empty,
    Finset.sum_empty, ZMod.val_zero, pow_zero, mul_one]

/-! ### Lemma `lem:dbe-ss-g0-g1`: `G_0 = G_1` (`main.tex:881-930`) -/

/-- **Lemma `lem:dbe-ss-g0-g1`** (`main.tex:881-930`): games `G_0` and `G_1` have identical output
distributions (`ssGame0 = ssGame1`). -/
theorem ssGame0_eq_ssGame1 (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    ssGame0 BG hL H A = ssGame1 BG hL H A := by
  have hsetup : ssGame0 BG hL H A =
      A.init.bind fun ⟨Stilde, st₁⟩ ↦
      BG.uniformZN.bind fun α ↦
      BG.uniformGp₁.bind fun u ↦
      (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
      (PMF.uniformOfFintype H.Seed).bind fun seed ↦
      let UL : Fin (2 * L) → BG.G := fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m
      let pp := mkDBESSPublicParams BG hL H α UL seed
      (sampleFin (fun j : Fin L ↦ dbeSSGenKey BG H j pp)).bind fun keys ↦
      (A.challenge st₁ pp (publicKeysOn Stilde keys)).bind fun ⟨Sstar, st₂⟩ ↦
      if Sstar ⊆ Stilde then
        (dbeSSEncaps BG H Sstar (fun j _ ↦ (keys j).2) pp).bind fun ⟨ch, ck₀⟩ ↦
        (PMF.uniformOfFintype (BitString secParam)).bind fun ck₁ ↦
        (PMF.uniformOfFintype Bool).bind fun μ ↦
        (A.guess st₂ ch (if μ then ck₁ else ck₀)).map fun μ' ↦ (μ == μ')
      else
        PMF.uniformOfFintype Bool := by
    rw [show ssGame0 BG hL H A = semiStaticGame (dbeSS BG L hL H) A from rfl,
      semiStaticGame_eq_bind, dbeSS_setup, dbeSS_genKey, dbeSS_encaps, dbeSSSetup_eq_bind]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [hsetup]
  dsimp only [ssGame1, dbeSSSimCore]
  rw [PMF.bind_comm A.init BG.uniformZN]
  refine pmf_bind_congr_support BG.uniformZN fun α _ ↦ ?_
  rw [PMF.bind_comm A.init BG.uniformGp₁]
  refine pmf_bind_congr_support BG.uniformGp₁ fun u _ ↦ ?_
  rw [PMF.bind_comm A.init (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃))]
  refine pmf_bind_congr_support (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)) fun Y hYsupp ↦ ?_
  have hY : ∀ m, Y m ∈ BG.Gp₃ := fun m ↦
    BG.mem_Gp₃_of_mem_support_uniformGp₃ ((mem_support_sampleFin_iff _ _).mp hYsupp m)
  rw [PMF.bind_comm A.init (PMF.uniformOfFintype H.Seed)]
  refine pmf_bind_congr_support (PMF.uniformOfFintype H.Seed) fun seed _ ↦ ?_
  let UL : Fin (2 * L) → BG.G := fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m
  let pp := mkDBESSPublicParams BG hL H α UL seed
  conv_rhs => rw [PMF.bind_comm BG.uniformGp₁ A.init]
  refine pmf_bind_congr_support A.init fun ⟨Stilde, st₁⟩ _ ↦ ?_
  -- Factor `sampleFin (fun j ↦ dbeSSGenKey ...)` into `γ` and `Y'`.
  have hgen : sampleFin (fun j : Fin L ↦ dbeSSGenKey BG H j pp) =
      (sampleFin (fun _ : Fin L ↦ BG.uniformZN)).bind fun γ ↦
        (sampleFin (fun _ : Fin L ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃))).map fun Y' j ↦
          (({ K := BG.gpow (pp.U ⟨revIdx j, revIdx_ne_L j⟩) (γ j) * Y' j (Fin.rev j) },
            { V := BG.gpow pp.g (γ j)
              Vk := fun k ↦ if k = Fin.rev j then none else
                some (BG.gpow (pp.U ⟨lowerIdx k, lowerIdx_ne_L k⟩) (γ j) * Y' j k) }) :
            DBESSUserSecretKey BG × DBESSUserPublicKey BG L) :=
    sampleFin_bind_indep (fun _ ↦ BG.uniformZN)
      (fun _ ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃))
      (fun j γ Y' ↦
        (({ K := BG.gpow (pp.U ⟨revIdx j, revIdx_ne_L j⟩) γ * Y' (Fin.rev j) },
          { V := BG.gpow pp.g γ
            Vk := fun k ↦ if k = Fin.rev j then none else
              some (BG.gpow (pp.U ⟨lowerIdx k, lowerIdx_ne_L k⟩) γ * Y' k) }) :
          DBESSUserSecretKey BG × DBESSUserPublicKey BG L))
  rw [hgen, PMF.bind_bind]
  -- Reparametrize `γ j ↦ γ' j - α ^ (j.val + 1)` on the LHS.
  have hγ_shift : (sampleFin (fun _ : Fin L ↦ BG.uniformZN)).map
      (fun γ' j ↦ γ' j - α ^ (j.val + 1)) = sampleFin (fun _ : Fin L ↦ BG.uniformZN) := by
    rw [sampleFin_map_pointwise _ (fun j x ↦ x - α ^ (j.val + 1))]
    congr 1; funext j
    exact PMF.uniformOfFintype_map_equiv (Equiv.subRight (α ^ (j.val + 1)))
  conv_lhs => rw [← hγ_shift, PMF.bind_map]
  conv_rhs => rw [PMF.bind_comm BG.uniformGp₁ (sampleFin (fun _ : Fin L ↦ BG.uniformZN))]
  refine pmf_bind_congr_support (sampleFin (fun _ : Fin L ↦ BG.uniformZN)) fun γ' _ ↦ ?_
  dsimp only [Function.comp_def]
  let corr : Fin L → Fin L → BG.G := fun j k ↦
    (Y (shiftIdx j k))⁻¹ * BG.gpow (Y (lowerIdx k)) (α ^ (j.val + 1))
  have hcorr_mem : ∀ j k, corr j k ∈ BG.Gp₃ := fun j k ↦
    Subgroup.mul_mem BG.Gp₃ (Subgroup.inv_mem BG.Gp₃ (hY _)) (BG.gpow_mem_Gp₃ (hY _) _)
  have hY'_shift :
      (sampleFin (fun _ : Fin L ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃))).map
        (fun Y' j k ↦ corr j k * Y' j k) =
      sampleFin (fun _ : Fin L ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃)) := by
    refine (sampleFin_map_pointwise
      (fun _ : Fin L ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃))
      (fun j y k ↦ corr j k * y k)).trans ?_
    congr 1; funext j
    refine (sampleFin_map_pointwise (fun _ : Fin L ↦ BG.uniformGp₃)
      (fun k x ↦ corr j k * x)).trans ?_
    congr 1; funext k
    exact BG.map_mul_uniformGp₃ (hcorr_mem j k)
  have hY'_map :
      PMF.map (fun Y' j ↦
        (({ K := BG.gpow (pp.U ⟨revIdx j, revIdx_ne_L j⟩) (γ' j - α ^ (j.val + 1)) *
             Y' j (Fin.rev j) },
          { V := BG.gpow pp.g (γ' j - α ^ (j.val + 1))
            Vk := fun k ↦ if k = Fin.rev j then none else
              some (BG.gpow (pp.U ⟨lowerIdx k, lowerIdx_ne_L k⟩) (γ' j - α ^ (j.val + 1)) *
                Y' j k) }) : DBESSUserSecretKey BG × DBESSUserPublicKey BG L))
        (sampleFin (fun _ : Fin L ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃))) =
      PMF.map (fun Y' j ↦
        (({ K := BG.gpow (pp.U ⟨revIdx j, revIdx_ne_L j⟩) (γ' j - α ^ (j.val + 1)) *
             (corr j (Fin.rev j) * Y' j (Fin.rev j)) },
          { V := BG.gpow pp.g (γ' j - α ^ (j.val + 1))
            Vk := fun k ↦ if k = Fin.rev j then none else
              some (BG.gpow (pp.U ⟨lowerIdx k, lowerIdx_ne_L k⟩) (γ' j - α ^ (j.val + 1)) *
                (corr j k * Y' j k)) }) : DBESSUserSecretKey BG × DBESSUserPublicKey BG L))
        (sampleFin (fun _ : Fin L ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃))) := by
    conv_lhs => rw [← hY'_shift]
    rw [PMF.map_comp]
    rfl
  rw [hY'_map, PMF.bind_map]
  conv_rhs =>
    rw [PMF.bind_comm BG.uniformGp₁
      (sampleFin (fun _ : Fin L ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃)))]
  refine pmf_bind_congr_support
    (sampleFin (fun _ : Fin L ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃))) fun Y' _ ↦ ?_
  have hupk_eq : ∀ j : Fin L,
      ({ V := BG.gpow pp.g (γ' j - α ^ (j.val + 1))
         Vk := fun k ↦ if k = Fin.rev j then none else
           some (BG.gpow (pp.U ⟨lowerIdx k, lowerIdx_ne_L k⟩) (γ' j - α ^ (j.val + 1)) *
             (corr j k * Y' j k)) } : DBESSUserPublicKey BG L) =
      { V := BG.gpow BG.g₁ (γ' j) * (pp.A j)⁻¹
        Vk := fun k ↦ if k = Fin.rev j then none else
          some (BG.gpow (UL (lowerIdx k)) (γ' j) * (UL (shiftIdx j k))⁻¹ * Y' j k) } := by
    intro j
    congr 1
    · exact BG.gpow_sub BG.g₁ (γ' j) (α ^ (j.val + 1))
    · funext k
      split_ifs with hk
      · rfl
      · congr 1
        have hshift_exp : (lowerIdx k).val + 1 + (j.val + 1) = (shiftIdx j k).val + 1 := by
          rw [lowerIdx_val, shiftIdx_val]; omega
        have hinv_cancel : (BG.gpow (UL (lowerIdx k)) (α ^ (j.val + 1)))⁻¹ * corr j k =
            (UL (shiftIdx j k))⁻¹ := by
          dsimp only [UL, corr]
          rw [BG.mul_gpow, ← BG.gpow_mul, ← pow_add, hshift_exp, mul_inv, mul_inv, mul_assoc,
            mul_left_comm (BG.gpow (Y (lowerIdx k)) (α ^ (j.val + 1)))⁻¹, inv_mul_cancel, mul_one]
        change BG.gpow (UL (lowerIdx k)) (γ' j - α ^ (j.val + 1)) * (corr j k * Y' j k) = _
        rw [BG.gpow_sub, mul_assoc, ← mul_assoc _ (corr j k), hinv_cancel, mul_assoc]
  have hpub_eq :
      publicKeysOn Stilde (fun j ↦
        (({ K := BG.gpow (pp.U ⟨revIdx j, revIdx_ne_L j⟩) (γ' j - α ^ (j.val + 1)) *
             (corr j (Fin.rev j) * Y' j (Fin.rev j)) },
          { V := BG.gpow pp.g (γ' j - α ^ (j.val + 1))
            Vk := fun k ↦ if k = Fin.rev j then none else
              some (BG.gpow (pp.U ⟨lowerIdx k, lowerIdx_ne_L k⟩) (γ' j - α ^ (j.val + 1)) *
                (corr j k * Y' j k)) }) :
          DBESSUserSecretKey BG × DBESSUserPublicKey BG L)) =
      fun j ↦ if j ∈ Stilde then some
        ({ V := BG.gpow BG.g₁ (γ' j) * (pp.A j)⁻¹
           Vk := fun k ↦ if k = Fin.rev j then none else
             some (BG.gpow (UL (lowerIdx k)) (γ' j) * (UL (shiftIdx j k))⁻¹ * Y' j k) } :
          DBESSUserPublicKey BG L)
      else none := by
    funext j
    rw [publicKeysOn_apply, hupk_eq j]
  simp only [Function.comp_def, hpub_eq]
  conv_rhs => rw [PMF.bind_comm BG.uniformGp₁ (A.challenge st₁ pp _)]
  refine pmf_bind_congr_support (A.challenge st₁ pp _) fun ⟨Sstar, st₂⟩ _ ↦ ?_
  by_cases hsub : Sstar ⊆ Stilde
  · simp only [hsub, ↓reduceIte, dbeSSEncaps_eq_map, PMF.bind_map, PMF.pure_bind,
      Function.comp_def]
    have hprod_eq : (∏ j ∈ Sstar.attach,
        pp.A j.1 * BG.gpow pp.g (γ' j.1 - α ^ (j.1.val + 1))) =
        BG.gpow BG.g₁ (∑ j ∈ Sstar, γ' j) := by
      have hterm : ∀ j ∈ Sstar.attach,
          pp.A j.1 * BG.gpow pp.g (γ' j.1 - α ^ (j.1.val + 1)) = BG.gpow BG.g₁ (γ' j.1) := by
        intro j _
        change BG.gpow BG.g₁ (α ^ (j.1.val + 1)) * BG.gpow BG.g₁ (γ' j.1 - α ^ (j.1.val + 1)) = _
        rw [← BG.gpow_add, add_sub_cancel]
      rw [Finset.prod_congr rfl hterm, Finset.prod_attach Sstar (fun j ↦ BG.gpow BG.g₁ (γ' j)),
        ← BG.gpow_sum]
    rw [hprod_eq]
    conv_rhs => rw [← BG.map_gpow_g₁_uniformZN, PMF.bind_map]
    refine pmf_bind_congr_support BG.uniformZN fun t _ ↦ ?_
    have hC₂ : BG.gpow (BG.gpow BG.g₁ (∑ j ∈ Sstar, γ' j)) t =
        BG.gpow (BG.gpow BG.g₁ t) (∑ j ∈ Sstar, γ' j) := by
      rw [← BG.gpow_mul, ← BG.gpow_mul, mul_comm]
    have hOm : BG.gpowT pp.Omega t = BG.e (BG.gpow BG.g₁ t) (UL (omittedIdx hL)) :=
      (BG.pairing_gpow_left BG.g₁ (UL (omittedIdx hL)) t).symm
    dsimp only [Function.comp_def]
    rw [hC₂, hOm]
    rfl
  · simp only [hsub, ↓reduceIte, PMF.bind_const]

/-- Counterexample supporting `## Formalization Notes` (`main.tex:908`): in the proof of Lemma
`lem:dbe-ss-g0-g1`, using uninverted `U_{j+i}` instead of `U_{j+i}⁻¹` in
`V_{i,j} = U_j^{γ'_i} U_{j+i}^{-1} Y'_{i,j}` violates `IsValid` (and therefore differs from `G_0`).
Demonstrated concretely on `zmodBilinearGroup 3 2 5` with `L = 2`, `α = 1`, `u = g₁`, `Y = 1`,
`γ'_0 = 0`, `Y' = 1`, user `i = 0`, slot `j = 0`. -/
theorem lem_g0_g1_sign_counterexample :
    let BG := zmodBilinearGroup 3 2 5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    let H := affineHashFamily BG.GT 1
    let seed : H.Seed := Classical.choice H.nonemptySeed
    let α : ZMod BG.N := 1
    let UL : Fin (2 * 2) → BG.G := fun m ↦ BG.gpow BG.g₁ (α ^ (m.val + 1)) * 1
    let pp := mkDBESSPublicParams BG (by decide : 0 < 2) H α UL seed
    let upkBad : DBESSUserPublicKey BG 2 :=
      { V := BG.gpow BG.g₁ 0 * (pp.A ⟨0, by decide⟩)⁻¹
        Vk := fun k ↦
          if k = Fin.rev ⟨0, by decide⟩ then none
          else some (BG.gpow (UL (lowerIdx k)) 0 * UL (shiftIdx ⟨0, by decide⟩ k) * 1) }
    dbeSSIsValid BG (by decide) H ⟨0, by decide⟩ upkBad pp = false := by
  intro BG H seed α UL pp upkBad
  rw [Bool.eq_false_iff]
  intro hvalid
  rw [dbeSSIsValid_eq_true_iff] at hvalid
  obtain ⟨v, hv, hpair⟩ := hvalid ⟨0, by decide⟩ (by decide)
  have hv_eq : v = BG.g₁ := by
    have h1 : upkBad.Vk ⟨0, by decide⟩ = some BG.g₁ := by
      simp [upkBad, UL, α]
    rw [h1] at hv
    exact Option.some.inj hv.symm
  subst hv_eq
  have hV : upkBad.V = BG.g₁⁻¹ := by
    simp [upkBad, pp, mkDBESSPublicParams_A, α]
  have hUL : pp.U ⟨lastIdx (by decide : 0 < 2), lastIdx_ne_L _⟩ = BG.g₁ := by
    simp [pp, mkDBESSPublicParams_U, UL, α]
  have hA1 : pp.AExt ⟨2 - 1 - 0, by decide⟩ = BG.g₁ := by
    rw [mkDBESSPublicParams_AExt]; simp [α]
  rw [hV, hUL, hA1, map_inv, MonoidHom.inv_apply] at hpair
  have hsq : BG.e BG.g₁ BG.g₁ ^ 2 = 1 := by
    rw [sq, ← inv_eq_iff_mul_eq_one]
    exact hpair
  have hdvd : orderOf (BG.e BG.g₁ BG.g₁) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hord := BG.orderOf_e_g₁
  change orderOf (BG.e BG.g₁ BG.g₁) = 3 at hord
  rw [hord] at hdvd
  omega

/-! ### Lemma `lem:dbe-ss-g1-g2`: `G_1 → G_2` via SD (`main.tex:932-965`) -/

/-- Explicit Subgroup Decision reduction `B` from a semi-static adversary `A`
(`lem:dbe-ss-g1-g2`, `main.tex:939-957`). -/
@[expose] noncomputable def sdReduction (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) : SDDistinguisher BG := fun inst ↦
  BG.uniformZN.bind fun α ↦
  BG.uniformGp₁.bind fun u ↦
  (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
  (PMF.uniformOfFintype H.Seed).bind fun seed ↦
  let UL : Fin (2 * L) → BG.G := fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m
  dbeSSSimCore BG hL H A α UL seed inst.Z
    (PMF.pure (H.hash seed (BG.e inst.Z (UL (omittedIdx hL)))))

/-- `sdGame0 BG (sdReduction A) = ssGame1 A`. -/
theorem sdGame0_sdReduction_eq_ssGame1 (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    sdGame0 BG (sdReduction BG hL H A) = ssGame1 BG hL H A := by
  rw [sdGame0_eq_bind]
  dsimp only [sdReduction, ssGame1]
  rw [PMF.bind_comm BG.uniformGp₁ BG.uniformZN]
  congr 1; funext α
  rw [PMF.bind_comm BG.uniformGp₁ BG.uniformGp₁]
  congr 1; funext u
  rw [PMF.bind_comm BG.uniformGp₁ (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃))]
  congr 1; funext Y
  rw [PMF.bind_comm BG.uniformGp₁ (PMF.uniformOfFintype H.Seed)]

/-- `sdGame1 BG (sdReduction A) = ssGame2 A`. -/
theorem sdGame1_sdReduction_eq_ssGame2 (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    sdGame1 BG (sdReduction BG hL H A) = ssGame2 BG hL H A := by
  rw [sdGame1_eq_bind]
  dsimp only [sdReduction, ssGame2]
  have hcomm : ∀ {γ : Type} (μ : PMF γ) (f : γ → BG.G → BG.G → Game),
      (BG.uniformGp₁.bind fun X₁ ↦ BG.uniformGp₂.bind fun R₁ ↦ μ.bind fun x ↦ f x X₁ R₁) =
        μ.bind fun x ↦ BG.uniformGp₁.bind fun X₁ ↦ BG.uniformGp₂.bind fun R₁ ↦ f x X₁ R₁ := by
    intro γ μ f
    calc
      _ = BG.uniformGp₁.bind fun X₁ ↦ μ.bind fun x ↦ BG.uniformGp₂.bind fun R₁ ↦ f x X₁ R₁ := by
        congr 1; funext X₁; exact PMF.bind_comm BG.uniformGp₂ μ _
      _ = _ := PMF.bind_comm BG.uniformGp₁ μ _
  rw [hcomm BG.uniformZN]
  congr 1; funext α
  rw [hcomm BG.uniformGp₁]
  congr 1; funext u
  rw [hcomm (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃))]
  congr 1; funext Y
  rw [hcomm (PMF.uniformOfFintype H.Seed)]

/-- **Lemma `lem:dbe-ss-g1-g2`** (`main.tex:932-965`): distinguishing `G_1` from `G_2` is
identically equal to the SD advantage of `sdReduction`. -/
theorem advantage_ssGame1_ssGame2_eq_sdAdvantage (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    Game.advantage (ssGame1 BG hL H A) (ssGame2 BG hL H A) =
      sdAdvantage BG (sdReduction BG hL H A) := by
  rw [sdAdvantage_eq_advantage, sdGame0_sdReduction_eq_ssGame1, sdGame1_sdReduction_eq_ssGame2]

/-- Explicit `CH-SF` variant of `G_2` (`main.tex:817-820`) using an independent random exponent
`d ← ZMod N` in `C₂* = X₁^{∑_{j ∈ S*} γ'_j} * R₁^d`. -/
@[expose] noncomputable def ssGame2CHSF (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H)) : Game :=
  BG.uniformZN.bind fun α ↦
  BG.uniformGp₁.bind fun u ↦
  (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)).bind fun Y ↦
  (PMF.uniformOfFintype H.Seed).bind fun seed ↦
  BG.uniformGp₁.bind fun X₁ ↦
  BG.uniformGp₂.bind fun R₁ ↦
  let UL : Fin (2 * L) → BG.G := fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m
  let pp := mkDBESSPublicParams BG hL H α UL seed
  A.init.bind fun ⟨Stilde, st₁⟩ ↦
  (sampleFin (fun _ : Fin L ↦ BG.uniformZN)).bind fun γ' ↦
  (sampleFin (fun _ : Fin L ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃))).bind fun Y' ↦
  let upks : Fin L → DBESSUserPublicKey BG L := fun i ↦
    { V := BG.gpow BG.g₁ (γ' i) * (pp.A i)⁻¹
      Vk := fun k ↦
        if k = Fin.rev i then none
        else some (BG.gpow (UL (lowerIdx k)) (γ' i) * (UL (shiftIdx i k))⁻¹ * Y' i k) }
  (A.challenge st₁ pp (fun j ↦ if j ∈ Stilde then some (upks j) else none)).bind fun ⟨Sstar, st₂⟩ ↦
  if Sstar ⊆ Stilde then
    BG.uniformZN.bind fun d ↦
    let ch : DBESSCiphertextHeader BG :=
      { C₁ := X₁ * R₁
        C₂ := BG.gpow X₁ (∑ j ∈ Sstar, γ' j) * BG.gpow R₁ d }
    let ck₀ := H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL)))
    (PMF.uniformOfFintype (BitString secParam)).bind fun ck₁ ↦
    (PMF.uniformOfFintype Bool).bind fun μ ↦
    (A.guess st₂ ch (if μ then ck₁ else ck₀)).map fun μ' ↦ (μ == μ')
  else
    PMF.uniformOfFintype Bool

/-- CRT justification of `CH-SF` in `lem:dbe-ss-g1-g2` (`main.tex:959-964`): whenever `A` always
outputs a nonempty challenge set `S*`, `ssGame2` is identically distributed to `ssGame2CHSF` with
independent random `d ← ZMod N`. -/
theorem ssGame2_eq_chSF_of_nonempty (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (A : SemiStaticAdversary (dbeSS BG L hL H))
    (hne : ∀ st₁ pp upks Sstar st₂,
      (Sstar, st₂) ∈ (A.challenge st₁ pp upks).support → Sstar.Nonempty) :
    ssGame2 BG hL H A = ssGame2CHSF BG hL H A := by
  dsimp only [ssGame2, ssGame2CHSF, dbeSSSimCore]
  refine pmf_bind_congr_support BG.uniformZN fun α _ ↦ ?_
  refine pmf_bind_congr_support BG.uniformGp₁ fun u hu ↦ ?_
  have hu₁ : u ∈ BG.Gp₁ := BG.mem_Gp₁_of_mem_support_uniformGp₁ hu
  refine pmf_bind_congr_support (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)) fun Y hYsupp ↦ ?_
  have hY : ∀ m, Y m ∈ BG.Gp₃ := fun m ↦
    BG.mem_Gp₃_of_mem_support_uniformGp₃ ((mem_support_sampleFin_iff _ _).mp hYsupp m)
  refine pmf_bind_congr_support (PMF.uniformOfFintype H.Seed) fun seed _ ↦ ?_
  refine pmf_bind_congr_support BG.uniformGp₁ fun X₁ hX₁ ↦ ?_
  have hX₁₁ : X₁ ∈ BG.Gp₁ := BG.mem_Gp₁_of_mem_support_uniformGp₁ hX₁
  refine pmf_bind_congr_support BG.uniformGp₂ fun R₁ hR₁ ↦ ?_
  have hR₁₂ : R₁ ∈ BG.Gp₂ := BG.mem_Gp₂_of_mem_support_uniformGp₂ hR₁
  refine pmf_bind_congr_support A.init fun ⟨Stilde, st₁⟩ _ ↦ ?_
  have hsplit : sampleFin (fun _ : Fin L ↦ BG.uniformZN) =
      (sampleFin (fun _ : Fin L ↦ PMF.uniformOfFintype (ZMod BG.p₁ × ZMod BG.p₃))).bind fun γ13 ↦
      (sampleFin (fun _ : Fin L ↦ PMF.uniformOfFintype (ZMod BG.p₂))).map fun γ2 i ↦
        BG.crtEquiv.symm ((γ13 i).1, γ2 i, (γ13 i).2) := by
    rw [← sampleFin_bind_indep
      (fun _ : Fin L ↦ PMF.uniformOfFintype (ZMod BG.p₁ × ZMod BG.p₃))
      (fun _ : Fin L ↦ PMF.uniformOfFintype (ZMod BG.p₂))
      (fun _ p a₂ ↦ BG.crtEquiv.symm (p.1, a₂, p.2))]
    congr 1; funext _
    rw [← PMF.bind_pure BG.uniformZN, BG.uniformZN_bind_crt]
    calc
      _ = (PMF.uniformOfFintype (ZMod BG.p₁)).bind fun a₁ ↦
          (PMF.uniformOfFintype (ZMod BG.p₃)).bind fun a₃ ↦
          (PMF.uniformOfFintype (ZMod BG.p₂)).map fun a₂ ↦
            BG.crtEquiv.symm (a₁, a₂, a₃) := by
        congr 1; funext a₁
        rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod BG.p₂)) (PMF.uniformOfFintype (ZMod BG.p₃))]
        rfl
      _ = _ := by
        exact PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl (ZMod BG.p₁ × ZMod BG.p₃))
          (fun p ↦ (PMF.uniformOfFintype (ZMod BG.p₂)).map fun a₂ ↦
            BG.crtEquiv.symm (p.1, a₂, p.2))
  rw [hsplit, PMF.bind_bind, PMF.bind_bind]
  refine pmf_bind_congr_support
    (sampleFin (fun _ : Fin L ↦ PMF.uniformOfFintype (ZMod BG.p₁ × ZMod BG.p₃))) fun γ13 _ ↦ ?_
  simp only [PMF.bind_map, Function.comp_def]
  let UL : Fin (2 * L) → BG.G := fun m ↦ BG.gpow u (α ^ (m.val + 1)) * Y m
  let pp := mkDBESSPublicParams BG hL H α UL seed
  have hupk_indep : ∀ (γ2 : Fin L → ZMod BG.p₂) (Y' : Fin L → Fin L → BG.G) (i : Fin L),
      ({ V := BG.gpow BG.g₁ (BG.crtEquiv.symm ((γ13 i).1, γ2 i, (γ13 i).2)) * (pp.A i)⁻¹
         Vk := fun k ↦ if k = Fin.rev i then none else
           some (BG.gpow (UL (lowerIdx k)) (BG.crtEquiv.symm ((γ13 i).1, γ2 i, (γ13 i).2)) *
             (UL (shiftIdx i k))⁻¹ * Y' i k) } : DBESSUserPublicKey BG L) =
      { V := BG.gpow BG.g₁ (BG.crtEquiv.symm ((γ13 i).1, 0, (γ13 i).2)) * (pp.A i)⁻¹
        Vk := fun k ↦ if k = Fin.rev i then none else
          some (BG.gpow (UL (lowerIdx k)) (BG.crtEquiv.symm ((γ13 i).1, 0, (γ13 i).2)) *
            (UL (shiftIdx i k))⁻¹ * Y' i k) } := by
    intro γ2 Y' i
    congr 1
    · rw [BG.gpow_eq_pow_crt₁ BG.g₁_mem_Gp₁, BG.gpow_eq_pow_crt₁ BG.g₁_mem_Gp₁,
        BG.crt₁_crtEquiv_symm, BG.crt₁_crtEquiv_symm]
    · funext k
      split_ifs with hk
      · rfl
      · congr 1; congr 1; congr 1
        dsimp only [UL]
        rw [BG.mul_gpow, BG.mul_gpow, BG.gpow_eq_pow_crt₁ (BG.gpow_mem_Gp₁ hu₁ _),
          BG.gpow_eq_pow_crt₁ (BG.gpow_mem_Gp₁ hu₁ _), BG.gpow_eq_pow_crt₃ (hY _),
          BG.gpow_eq_pow_crt₃ (hY _), BG.crt₁_crtEquiv_symm, BG.crt₁_crtEquiv_symm,
          BG.crt₃_crtEquiv_symm, BG.crt₃_crtEquiv_symm]
  have hX₁_indep : ∀ (Sstar : Finset (Fin L)) (γ2 : Fin L → ZMod BG.p₂),
      BG.gpow X₁ (∑ j ∈ Sstar, BG.crtEquiv.symm ((γ13 j).1, γ2 j, (γ13 j).2)) =
      BG.gpow X₁ (∑ j ∈ Sstar, BG.crtEquiv.symm ((γ13 j).1, 0, (γ13 j).2)) := by
    intro Sstar γ2
    rw [BG.gpow_eq_pow_crt₁ hX₁₁, BG.gpow_eq_pow_crt₁ hX₁₁, map_sum, map_sum]
    simp only [BG.crt₁_crtEquiv_symm]
  have hR₁_eq : ∀ (Sstar : Finset (Fin L)) (γ2 : Fin L → ZMod BG.p₂),
      BG.gpow R₁ (∑ j ∈ Sstar, BG.crtEquiv.symm ((γ13 j).1, γ2 j, (γ13 j).2)) =
      R₁ ^ (∑ j ∈ Sstar, γ2 j).val := by
    intro Sstar γ2
    rw [BG.gpow_eq_pow_crt₂ hR₁₂, map_sum]
    simp only [BG.crt₂_crtEquiv_symm]
  have hpub_congr : ∀ (γ2 : Fin L → ZMod BG.p₂) (Y' : Fin L → Fin L → BG.G),
      (fun j : Fin L ↦ if j ∈ Stilde then some
        ({ V := BG.gpow BG.g₁ (BG.crtEquiv.symm ((γ13 j).1, γ2 j, (γ13 j).2)) * (pp.A j)⁻¹
           Vk := fun k ↦ if k = Fin.rev j then none else
             some (BG.gpow (UL (lowerIdx k)) (BG.crtEquiv.symm ((γ13 j).1, γ2 j, (γ13 j).2)) *
               (UL (shiftIdx j k))⁻¹ * Y' j k) } : DBESSUserPublicKey BG L) else none) =
      (fun j : Fin L ↦ if j ∈ Stilde then some
        ({ V := BG.gpow BG.g₁ (BG.crtEquiv.symm ((γ13 j).1, 0, (γ13 j).2)) * (pp.A j)⁻¹
           Vk := fun k ↦ if k = Fin.rev j then none else
             some (BG.gpow (UL (lowerIdx k)) (BG.crtEquiv.symm ((γ13 j).1, 0, (γ13 j).2)) *
               (UL (shiftIdx j k))⁻¹ * Y' j k) } : DBESSUserPublicKey BG L) else none) := by
    intro γ2 Y'; funext j; rw [hupk_indep γ2 Y' j]
  have hchal_congr : ∀ (γ2 : Fin L → ZMod BG.p₂) (Y' : Fin L → Fin L → BG.G),
      A.challenge st₁ pp (fun j : Fin L ↦ if j ∈ Stilde then some
        ({ V := BG.gpow BG.g₁ (BG.crtEquiv.symm ((γ13 j).1, γ2 j, (γ13 j).2)) * (pp.A j)⁻¹
           Vk := fun k ↦ if k = Fin.rev j then none else
             some (BG.gpow (UL (lowerIdx k)) (BG.crtEquiv.symm ((γ13 j).1, γ2 j, (γ13 j).2)) *
               (UL (shiftIdx j k))⁻¹ * Y' j k) } : DBESSUserPublicKey BG L) else none) =
      A.challenge st₁ pp (fun j : Fin L ↦ if j ∈ Stilde then some
        ({ V := BG.gpow BG.g₁ (BG.crtEquiv.symm ((γ13 j).1, 0, (γ13 j).2)) * (pp.A j)⁻¹
           Vk := fun k ↦ if k = Fin.rev j then none else
             some (BG.gpow (UL (lowerIdx k)) (BG.crtEquiv.symm ((γ13 j).1, 0, (γ13 j).2)) *
               (UL (shiftIdx j k))⁻¹ * Y' j k) } : DBESSUserPublicKey BG L) else none) :=
    fun γ2 Y' ↦ congrArg (A.challenge st₁ pp) (hpub_congr γ2 Y')
  have hlhs_pub :
      ((sampleFin (fun _ : Fin L ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun γ2 ↦
        (sampleFin (fun _ : Fin L ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃))).bind fun Y' ↦
        (A.challenge st₁ pp (fun j ↦ if j ∈ Stilde then some
          { V := BG.gpow BG.g₁ (BG.crtEquiv.symm ((γ13 j).1, γ2 j, (γ13 j).2)) * (pp.A j)⁻¹
            Vk := fun k ↦ if k = Fin.rev j then none else
              some (BG.gpow (UL (lowerIdx k)) (BG.crtEquiv.symm ((γ13 j).1, γ2 j, (γ13 j).2)) *
                (UL (shiftIdx j k))⁻¹ * Y' j k) } else none)).bind fun ⟨Sstar, st₂⟩ ↦
        if Sstar ⊆ Stilde then
          (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL))))).bind fun ck₀ ↦
          (PMF.uniformOfFintype (BitString secParam)).bind fun ck₁ ↦
          (PMF.uniformOfFintype Bool).bind fun μ ↦
          (A.guess st₂ ⟨X₁ * R₁, BG.gpow (X₁ * R₁)
            (∑ j ∈ Sstar, BG.crtEquiv.symm ((γ13 j).1, γ2 j, (γ13 j).2))⟩
            (if μ then ck₁ else ck₀)).map fun μ' ↦ (μ == μ')
        else PMF.uniformOfFintype Bool) =
      ((sampleFin (fun _ : Fin L ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun γ2 ↦
        (sampleFin (fun _ : Fin L ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃))).bind fun Y' ↦
        (A.challenge st₁ pp (fun j ↦ if j ∈ Stilde then some
          { V := BG.gpow BG.g₁ (BG.crtEquiv.symm ((γ13 j).1, 0, (γ13 j).2)) * (pp.A j)⁻¹
            Vk := fun k ↦ if k = Fin.rev j then none else
              some (BG.gpow (UL (lowerIdx k)) (BG.crtEquiv.symm ((γ13 j).1, 0, (γ13 j).2)) *
                (UL (shiftIdx j k))⁻¹ * Y' j k) } else none)).bind fun ⟨Sstar, st₂⟩ ↦
        if Sstar ⊆ Stilde then
          (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL))))).bind fun ck₀ ↦
          (PMF.uniformOfFintype (BitString secParam)).bind fun ck₁ ↦
          (PMF.uniformOfFintype Bool).bind fun μ ↦
          (A.guess st₂ ⟨X₁ * R₁, BG.gpow (X₁ * R₁)
            (∑ j ∈ Sstar, BG.crtEquiv.symm ((γ13 j).1, γ2 j, (γ13 j).2))⟩
            (if μ then ck₁ else ck₀)).map fun μ' ↦ (μ == μ')
        else PMF.uniformOfFintype Bool) := by
    congr 1; funext γ2; congr 1; funext Y'; rw [hchal_congr γ2 Y']
  have hrhs_pub :
      ((sampleFin (fun _ : Fin L ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun γ2 ↦
        (sampleFin (fun _ : Fin L ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃))).bind fun Y' ↦
        (A.challenge st₁ pp (fun j ↦ if j ∈ Stilde then some
          { V := BG.gpow BG.g₁ (BG.crtEquiv.symm ((γ13 j).1, γ2 j, (γ13 j).2)) * (pp.A j)⁻¹
            Vk := fun k ↦ if k = Fin.rev j then none else
              some (BG.gpow (UL (lowerIdx k)) (BG.crtEquiv.symm ((γ13 j).1, γ2 j, (γ13 j).2)) *
                (UL (shiftIdx j k))⁻¹ * Y' j k) } else none)).bind fun ⟨Sstar, st₂⟩ ↦
        if Sstar ⊆ Stilde then
          BG.uniformZN.bind fun d ↦
          (PMF.uniformOfFintype (BitString secParam)).bind fun ck₁ ↦
          (PMF.uniformOfFintype Bool).bind fun μ ↦
          (A.guess st₂ ⟨X₁ * R₁, BG.gpow X₁
            (∑ j ∈ Sstar, BG.crtEquiv.symm ((γ13 j).1, γ2 j, (γ13 j).2)) * BG.gpow R₁ d⟩
            (if μ then ck₁ else H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL))))).map
            fun μ' ↦ (μ == μ')
        else PMF.uniformOfFintype Bool) =
      ((sampleFin (fun _ : Fin L ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun γ2 ↦
        (sampleFin (fun _ : Fin L ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃))).bind fun Y' ↦
        (A.challenge st₁ pp (fun j ↦ if j ∈ Stilde then some
          { V := BG.gpow BG.g₁ (BG.crtEquiv.symm ((γ13 j).1, 0, (γ13 j).2)) * (pp.A j)⁻¹
            Vk := fun k ↦ if k = Fin.rev j then none else
              some (BG.gpow (UL (lowerIdx k)) (BG.crtEquiv.symm ((γ13 j).1, 0, (γ13 j).2)) *
                (UL (shiftIdx j k))⁻¹ * Y' j k) } else none)).bind fun ⟨Sstar, st₂⟩ ↦
        if Sstar ⊆ Stilde then
          BG.uniformZN.bind fun d ↦
          (PMF.uniformOfFintype (BitString secParam)).bind fun ck₁ ↦
          (PMF.uniformOfFintype Bool).bind fun μ ↦
          (A.guess st₂ ⟨X₁ * R₁, BG.gpow X₁
            (∑ j ∈ Sstar, BG.crtEquiv.symm ((γ13 j).1, γ2 j, (γ13 j).2)) * BG.gpow R₁ d⟩
            (if μ then ck₁ else H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL))))).map
            fun μ' ↦ (μ == μ')
        else PMF.uniformOfFintype Bool) := by
    congr 1; funext γ2; congr 1; funext Y'; rw [hchal_congr γ2 Y']
  rw [hlhs_pub, hrhs_pub]
  rw [PMF.bind_comm (sampleFin (fun _ : Fin L ↦ PMF.uniformOfFintype (ZMod BG.p₂)))
      (sampleFin (fun _ : Fin L ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃)))]
  conv_rhs =>
    rw [PMF.bind_comm (sampleFin (fun _ : Fin L ↦ PMF.uniformOfFintype (ZMod BG.p₂)))
      (sampleFin (fun _ : Fin L ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃)))]
  refine pmf_bind_congr_support
    (sampleFin (fun _ : Fin L ↦ sampleFin (fun _ : Fin L ↦ BG.uniformGp₃))) fun Y' _ ↦ ?_
  rw [PMF.bind_comm (sampleFin (fun _ : Fin L ↦ PMF.uniformOfFintype (ZMod BG.p₂)))
      (A.challenge st₁ pp _)]
  conv_rhs =>
    rw [PMF.bind_comm (sampleFin (fun _ : Fin L ↦ PMF.uniformOfFintype (ZMod BG.p₂)))
      (A.challenge st₁ pp _)]
  refine pmf_bind_congr_support (A.challenge st₁ pp _) fun ⟨Sstar, st₂⟩ hSsupp ↦ ?_
  by_cases hsub : Sstar ⊆ Stilde
  · simp only [hsub, ↓reduceIte, PMF.pure_bind, BG.mul_gpow, hX₁_indep, hR₁_eq]
    obtain ⟨j₀, hj₀⟩ := hne _ _ _ _ _ hSsupp
    rw [← sampleFin_bind_update (fun _ : Fin L ↦ PMF.uniformOfFintype (ZMod BG.p₂)) j₀]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    have hsum_upd : ∀ (g : Fin L → ZMod BG.p₂) (x : ZMod BG.p₂),
        (∑ j ∈ Sstar, Function.update g j₀ x j) =
          x + ∑ j ∈ Sstar.erase j₀, g j := by
      intro g x
      rw [← Finset.add_sum_erase Sstar _ hj₀, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp_rw [hsum_upd]
    have hlhs : ∀ g : Fin L → ZMod BG.p₂,
        ((PMF.uniformOfFintype (ZMod BG.p₂)).bind fun x ↦
          (PMF.uniformOfFintype (BitString secParam)).bind fun ck₁ ↦
          (PMF.uniformOfFintype Bool).bind fun μ ↦
            (A.guess st₂ ⟨X₁ * R₁, BG.gpow X₁ (∑ j ∈ Sstar,
              BG.crtEquiv.symm ((γ13 j).1, 0, (γ13 j).2)) *
              R₁ ^ (x + ∑ j ∈ Sstar.erase j₀, g j).val⟩
              (if μ then ck₁ else H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL))))).map
              fun μ' ↦ (μ == μ')) =
        (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun d₂ ↦
          (PMF.uniformOfFintype (BitString secParam)).bind fun ck₁ ↦
          (PMF.uniformOfFintype Bool).bind fun μ ↦
            (A.guess st₂ ⟨X₁ * R₁, BG.gpow X₁ (∑ j ∈ Sstar,
              BG.crtEquiv.symm ((γ13 j).1, 0, (γ13 j).2)) * R₁ ^ d₂.val⟩
              (if μ then ck₁ else H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL))))).map
              fun μ' ↦ (μ == μ') := fun g ↦
      PMF.uniformOfFintype_bind_equiv (Equiv.addRight (∑ j ∈ Sstar.erase j₀, g j))
        (fun d₂ ↦
          (PMF.uniformOfFintype (BitString secParam)).bind fun ck₁ ↦
          (PMF.uniformOfFintype Bool).bind fun μ ↦
            (A.guess st₂ ⟨X₁ * R₁, BG.gpow X₁ (∑ j ∈ Sstar,
              BG.crtEquiv.symm ((γ13 j).1, 0, (γ13 j).2)) * R₁ ^ d₂.val⟩
              (if μ then ck₁ else H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL))))).map
              fun μ' ↦ (μ == μ'))
    simp_rw [hlhs, PMF.bind_const]
    conv_rhs =>
      arg 2; ext d
      rw [BG.gpow_eq_pow_crt₂ hR₁₂]
    rw [← map_crt₂_uniformZN BG, PMF.bind_map]
    rfl
  · simp only [hsub, ↓reduceIte, PMF.bind_const]

/-! ### Lemma `lem:dbe-ss-h1-h2`: `H_{η, 1} = H_{η + 1, 0}` (`main.tex:1015-1035`) -/

/-- **Lemma `lem:dbe-ss-h1-h2`** (`main.tex:1015-1035`): `H_{η, 1}` and `H_{η + 1, 0}` have
identical output distributions because `crt₂ α` is independent of `crt₁ α` by CRT. -/
theorem ssHybrid1_eq_ssHybrid0_succ (BG : CompositeBilinearGroup) {L : ℕ} (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    (η : ℕ) (A : SemiStaticAdversary (dbeSS BG L hL H)) :
    ssHybrid1 BG hL H η A = ssHybrid0 BG hL H (η + 1) A := by
  dsimp only [ssHybrid1, ssHybrid0]
  rw [BG.uniformZN_bind_crt, BG.uniformZN_bind_crt]
  refine pmf_bind_congr_support (PMF.uniformOfFintype (ZMod BG.p₁)) fun α₁ _ ↦ ?_
  have hbody_indep : ∀ (α₂ : ZMod BG.p₂) (α₃ : ZMod BG.p₃) (u : BG.G) (_ : u ∈ BG.Gp₁)
      (Y : Fin (2 * L) → BG.G) (seed : H.Seed) (X₁ R₁ : BG.G)
      (c : Fin (2 * L) → ZMod BG.p₂),
      let α := BG.crtEquiv.symm (α₁, α₂, α₃)
      let α0 := BG.crtEquiv.symm (α₁, 0, 0)
      let UL := fun m : Fin (2 * L) ↦ BG.gpow u (α ^ (m.val + 1)) * BG.g₂ ^ (c m).val * Y m
      let UL0 := fun m : Fin (2 * L) ↦ BG.gpow u (α0 ^ (m.val + 1)) * BG.g₂ ^ (c m).val * Y m
      dbeSSSimCore BG hL H A α UL seed (X₁ * R₁)
        (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL))))) =
      dbeSSSimCore BG hL H A α0 UL0 seed (X₁ * R₁)
        (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL0 (omittedIdx hL))))) := by
    intro α₂ α₃ u hu Y seed X₁ R₁ c
    have hUL_pt : ∀ m : Fin (2 * L),
        BG.gpow u (BG.crtEquiv.symm (α₁, α₂, α₃) ^ (m.val + 1)) * BG.g₂ ^ (c m).val * Y m =
        BG.gpow u (BG.crtEquiv.symm (α₁, 0, 0) ^ (m.val + 1)) * BG.g₂ ^ (c m).val * Y m := by
      intro m
      rw [BG.gpow_eq_pow_crt₁ hu, BG.gpow_eq_pow_crt₁ hu, map_pow, map_pow,
        BG.crt₁_crtEquiv_symm, BG.crt₁_crtEquiv_symm]
    have hUL : (fun m : Fin (2 * L) ↦
        BG.gpow u (BG.crtEquiv.symm (α₁, α₂, α₃) ^ (m.val + 1)) * BG.g₂ ^ (c m).val * Y m) =
        fun m : Fin (2 * L) ↦
        BG.gpow u (BG.crtEquiv.symm (α₁, 0, 0) ^ (m.val + 1)) * BG.g₂ ^ (c m).val * Y m :=
      funext hUL_pt
    have hα_crt :
        BG.crt₁ (BG.crtEquiv.symm (α₁, α₂, α₃)) = BG.crt₁ (BG.crtEquiv.symm (α₁, 0, 0)) := by
      rw [BG.crt₁_crtEquiv_symm, BG.crt₁_crtEquiv_symm]
    dsimp only
    rw [hUL, hUL_pt (omittedIdx hL)]
    exact dbeSSSimCore_congr BG hL H A hα_crt (fun _ _ ↦ rfl) rfl _ _ _
  -- Push `(α₂, α₃)` inside `u, Y, seed, X₁, R₁` on both sides.
  have hpush : ∀ {γ : Type} (μ : PMF γ) (f : γ → ZMod BG.p₂ → ZMod BG.p₃ → Game),
      ((PMF.uniformOfFintype (ZMod BG.p₂)).bind fun α₂ ↦
        (PMF.uniformOfFintype (ZMod BG.p₃)).bind fun α₃ ↦ μ.bind fun x ↦ f x α₂ α₃) =
      μ.bind fun x ↦ (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun α₂ ↦
        (PMF.uniformOfFintype (ZMod BG.p₃)).bind fun α₃ ↦ f x α₂ α₃ := by
    intro γ μ f
    calc
      _ = (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun α₂ ↦ μ.bind fun x ↦
            (PMF.uniformOfFintype (ZMod BG.p₃)).bind fun α₃ ↦ f x α₂ α₃ := by
        congr 1; funext α₂; exact PMF.bind_comm (PMF.uniformOfFintype (ZMod BG.p₃)) μ _
      _ = _ := PMF.bind_comm (PMF.uniformOfFintype (ZMod BG.p₂)) μ _
  rw [hpush BG.uniformGp₁, hpush BG.uniformGp₁]
  refine pmf_bind_congr_support BG.uniformGp₁ fun u hu ↦ ?_
  have hu₁ : u ∈ BG.Gp₁ := BG.mem_Gp₁_of_mem_support_uniformGp₁ hu
  rw [hpush (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)),
    hpush (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃))]
  refine pmf_bind_congr_support (sampleFin (fun _ : Fin (2 * L) ↦ BG.uniformGp₃)) fun Y _ ↦ ?_
  rw [hpush (PMF.uniformOfFintype H.Seed), hpush (PMF.uniformOfFintype H.Seed)]
  refine pmf_bind_congr_support (PMF.uniformOfFintype H.Seed) fun seed _ ↦ ?_
  rw [hpush BG.uniformGp₁, hpush BG.uniformGp₁]
  refine pmf_bind_congr_support BG.uniformGp₁ fun X₁ _ ↦ ?_
  rw [hpush BG.uniformGp₂, hpush BG.uniformGp₂]
  refine pmf_bind_congr_support BG.uniformGp₂ fun R₁ _ ↦ ?_
  let F : (Fin (2 * L) → ZMod BG.p₂) → Game := fun c ↦
    let α0 := BG.crtEquiv.symm (α₁, 0, 0)
    let UL0 := fun m : Fin (2 * L) ↦ BG.gpow u (α0 ^ (m.val + 1)) * BG.g₂ ^ (c m).val * Y m
    dbeSSSimCore BG hL H A α0 UL0 seed (X₁ * R₁)
      (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL0 (omittedIdx hL)))))
  have hlhs_eq :
      ((PMF.uniformOfFintype (ZMod BG.p₂)).bind fun α₂ ↦
        (PMF.uniformOfFintype (ZMod BG.p₃)).bind fun α₃ ↦
        (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun r ↦
        (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
        (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun rη ↦
        let α := BG.crtEquiv.symm (α₁, α₂, α₃)
        let UL : Fin (2 * L) → BG.G := fun m ↦
          BG.gpow u (α ^ (m.val + 1)) *
            BG.g₂ ^ (rη * BG.crt₂ α ^ (m.val + 1) + ∑ j : Fin η, r j * a j ^ (m.val + 1)).val *
            Y m
        dbeSSSimCore BG hL H A α UL seed (X₁ * R₁)
          (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL)))))) =
      (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun α₂ ↦
      (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun r ↦
      (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
      (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun rη ↦
        F (fun m ↦ rη * α₂ ^ (m.val + 1) + ∑ j : Fin η, r j * a j ^ (m.val + 1)) := by
    congr 1; funext α₂
    calc
      _ = (PMF.uniformOfFintype (ZMod BG.p₃)).bind fun _ ↦
            (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun r ↦
            (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
            (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun rη ↦
              F (fun m ↦ rη * α₂ ^ (m.val + 1) + ∑ j : Fin η, r j * a j ^ (m.val + 1)) := by
        congr 1; funext α₃; congr 1; funext r; congr 1; funext a; congr 1; funext rη
        simpa only [BG.crt₂_crtEquiv_symm] using
          hbody_indep α₂ α₃ u hu₁ Y seed X₁ R₁
            (fun m ↦ rη * α₂ ^ (m.val + 1) + ∑ j : Fin η, r j * a j ^ (m.val + 1))
      _ = _ := PMF.bind_const _ _
  have hrhs_eq :
      ((PMF.uniformOfFintype (ZMod BG.p₂)).bind fun α₂ ↦
        (PMF.uniformOfFintype (ZMod BG.p₃)).bind fun α₃ ↦
        (sampleFin (fun _ : Fin (η + 1) ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun r ↦
        (sampleFin (fun _ : Fin (η + 1) ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
        let α := BG.crtEquiv.symm (α₁, α₂, α₃)
        let UL : Fin (2 * L) → BG.G := fun m ↦
          BG.gpow u (α ^ (m.val + 1)) * BG.g₂ ^ (∑ j : Fin (η + 1), r j * a j ^ (m.val + 1)).val *
            Y m
        dbeSSSimCore BG hL H A α UL seed (X₁ * R₁)
          (PMF.pure (H.hash seed (BG.e (X₁ * R₁) (UL (omittedIdx hL)))))) =
      (sampleFin (fun _ : Fin (η + 1) ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun r ↦
      (sampleFin (fun _ : Fin (η + 1) ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
        F (fun m ↦ ∑ j : Fin (η + 1), r j * a j ^ (m.val + 1)) := by
    calc
      _ = (PMF.uniformOfFintype (ZMod BG.p₂)).bind fun _ ↦
          (PMF.uniformOfFintype (ZMod BG.p₃)).bind fun _ ↦
          (sampleFin (fun _ : Fin (η + 1) ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun r ↦
          (sampleFin (fun _ : Fin (η + 1) ↦ PMF.uniformOfFintype (ZMod BG.p₂))).bind fun a ↦
            F (fun m ↦ ∑ j : Fin (η + 1), r j * a j ^ (m.val + 1)) := by
        congr 1; funext α₂; congr 1; funext α₃; congr 1; funext r; congr 1; funext a
        exact hbody_indep α₂ α₃ u hu₁ Y seed X₁ R₁
          (fun m ↦ ∑ j : Fin (η + 1), r j * a j ^ (m.val + 1))
      _ = _ := by simp only [PMF.bind_const]
  rw [hlhs_eq, hrhs_eq]
  conv_rhs =>
    rw [sampleFin_succ_bind]
    arg 2; ext rη; arg 2; ext r
    rw [sampleFin_succ_bind]
  conv_rhs =>
    arg 2; ext rη
    rw [PMF.bind_comm (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂)))
      (PMF.uniformOfFintype (ZMod BG.p₂))]
  conv_rhs =>
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod BG.p₂)) (PMF.uniformOfFintype (ZMod BG.p₂))]
  congr 1; funext α₂
  conv_rhs =>
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod BG.p₂))
      (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂)))]
  congr 1; funext r
  conv_rhs =>
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod BG.p₂))
      (sampleFin (fun _ : Fin η ↦ PMF.uniformOfFintype (ZMod BG.p₂)))]
  congr 1; funext a
  congr 1; funext rη
  congr 1; funext m
  rw [Fin.sum_univ_succ]
  simp

end Papers.arxiv_2505_17527

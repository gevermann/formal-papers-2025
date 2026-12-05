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


public import Papers.arxiv_2505_17527.SemiStaticSecurity
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Probability.PMF.Uniform

/-!
# Eager Adaptive Queries and Gentry–Waters Hybrids

This module establishes the eager key pre-sampling equivalence for adaptive DBE games
(`runAdaptiveQueriesEager`, `adaptiveGame_eq_eager`), the Gentry–Waters slot-splitting
and zero-loss `(u, z)` reparametrization lemmas (`sampleFin_gwSplit`, `gw_u_z_reparam`),
the five hybrid games `gwAdGame0` through `gwAdGame4`, and the OMI SKE reduction
(`gwSKEReduction`, `advantage_gwSKEReduction`) for Lemma `lem:conv-ss-to-ad` of
Kwangsu Lee, *Adaptively Secure Distributed Broadcast Encryption with Linear-Size Public
Parameters* (`arXiv:2505.17527`).

## Main definitions

* `Papers.arxiv_2505_17527.runAdaptiveQueriesEager`, `mkGWKeys`, `gwSplitEquiv`: eager
  key pre-sampling model and Gentry–Waters slot partition.
* `Papers.arxiv_2505_17527.gwHybridCore`, `gwAdGame0` through `gwAdGame4`: hybrid games
  for the Gentry–Waters adaptive transformation.
* `Papers.arxiv_2505_17527.gwSKEReduction`: explicit OMI SKE reduction interpolating
  `gwAdGame1 ↔ gwAdGame2` and `gwAdGame3 ↔ gwAdGame4`.

## Main results

* `Papers.arxiv_2505_17527.adaptiveGame_eq_eager`: exact eager pre-sampling equivalence.
* `Papers.arxiv_2505_17527.sampleFin_gwSplit`, `gw_u_z_reparam`: Gentry–Waters slot
  decomposition and unobserved-bit reparametrization.
* `Papers.arxiv_2505_17527.gwAdGame0_eq_adaptiveGame`, `gwAdGame4_eq_uniform`,
  `advantage_gwSKEReduction`: endpoint and SKE-hop characterizations.
-/

public section

namespace Papers.arxiv_2505_17527

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Part 1: Eager Key Pre-Sampling for Adaptive Queries -/

/-- Execute at most `fuel` steps of the adaptive query phase using pre-sampled keys `keys`,
tracking only the generated set `gen` (`KQ`) and corrupted set `cor` (`CQ`). -/
@[expose] noncomputable def runAdaptiveQueriesEager {L : ℕ} (D : DBEScheme L)
    (A : AdaptiveAdversary D) (keys : Fin L → D.USK × D.UPK) :
    ℕ → A.State → Finset (Fin L) → Finset (Fin L) →
      PMF (Option (A.State × Finset (Fin L) × Finset (Fin L) × Finset (Fin L)))
  | 0, _, _, _ => PMF.pure none
  | fuel + 1, st, gen, cor =>
    (A.step st).bind fun ⟨q, st₁⟩ ↦
    match q with
    | .challenge Sstar => PMF.pure (some (st₁, gen, cor, Sstar))
    | .keyGen i =>
      if i ∉ gen then
        (A.receive st₁ (.keyGen (some (keys i).2))).bind fun st₂ ↦
          runAdaptiveQueriesEager D A keys fuel st₂ (insert i gen) cor
      else
        (A.receive st₁ (.keyGen none)).bind fun st₂ ↦
          runAdaptiveQueriesEager D A keys fuel st₂ gen cor
    | .keyCorrupt i =>
      if i ∉ cor ∧ i ∈ gen then
        (A.receive st₁ (.keyCorrupt (some (keys i).1))).bind fun st₂ ↦
          runAdaptiveQueriesEager D A keys fuel st₂ gen (insert i cor)
      else
        (A.receive st₁ (.keyCorrupt none)).bind fun st₂ ↦
          runAdaptiveQueriesEager D A keys fuel st₂ gen cor

/-- Helper: lazy adaptive key generation agrees identically with eager key pre-sampling. -/
private theorem runAdaptiveQueries_bind_eq_eager {L : ℕ} (D : DBEScheme L)
    (A : AdaptiveAdversary D) (pp : D.PP) (K : Option (A.State × AdaptiveOracleState D ×
      Finset (Fin L)) → Game) :
    ∀ (fuel : ℕ) (st : A.State) (ost : AdaptiveOracleState D),
      (runAdaptiveQueries D A pp fuel st ost).bind K =
        (sampleFin fun j : Fin L ↦ D.genKey j pp).bind fun keys ↦
        let keys' : Fin L → D.USK × D.UPK := fun j ↦ (ost.table j).getD (keys j)
        let gen₀ : Finset (Fin L) := Finset.univ.filter fun j ↦ (ost.table j).isSome
        (runAdaptiveQueriesEager D A keys' fuel st gen₀ ost.corrupted).bind fun res ↦
          match res with
          | none => K none
          | some (st', gen, cor, Sstar) =>
            K (some (st', ⟨fun j ↦ if j ∈ gen then some (keys' j) else none, cor⟩, Sstar))
  | 0, st, ost => by
    simp only [runAdaptiveQueries_zero, runAdaptiveQueriesEager, PMF.pure_bind, PMF.bind_const]
  | fuel + 1, st, ost => by
    rw [runAdaptiveQueries_succ]
    dsimp only [runAdaptiveQueriesEager]
    rw [PMF.bind_bind]
    conv_rhs =>
      simp only [PMF.bind_bind]
      rw [PMF.bind_comm (sampleFin fun j : Fin L ↦ D.genKey j pp) (A.step st)]
    congr 1; funext ⟨q, st₁⟩
    cases q with
    | challenge Sstar =>
      dsimp only
      have htab : ∀ keys : Fin L → D.USK × D.UPK,
          (fun j : Fin L ↦
            if j ∈ Finset.univ.filter (fun j ↦ (ost.table j).isSome) then
              some ((ost.table j).getD (keys j))
            else none) = ost.table := by
        intro keys; funext j
        cases hj : ost.table j <;> simp [hj]
      simp only [PMF.pure_bind, htab, PMF.bind_const]
    | keyGen i =>
      dsimp only
      cases hi : ost.table i with
      | none =>
        have hi_not : i ∉ Finset.univ.filter (fun j ↦ (ost.table j).isSome) := by
          simp [hi]
        simp only [hi_not, not_false_eq_true, ↓reduceIte, PMF.bind_bind]
        conv_rhs =>
          rw [← sampleFin_bind_update (fun j : Fin L ↦ D.genKey j pp) i]
          simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
          rw [PMF.bind_comm (sampleFin fun j : Fin L ↦ D.genKey j pp) (D.genKey i pp)]
        congr 1; funext ⟨usk, upk⟩
        simp only [Option.getD_none, Function.update_self]
        conv_rhs =>
          rw [PMF.bind_comm (sampleFin fun j : Fin L ↦ D.genKey j pp)
            (A.receive st₁ (.keyGen (some upk)))]
        congr 1; funext st₂
        rw [runAdaptiveQueries_bind_eq_eager D A pp K fuel st₂
          ⟨Function.update ost.table i (some (usk, upk)), ost.corrupted⟩]
        congr 1; funext keys
        have hkeys_eq : (fun j : Fin L ↦ (Function.update ost.table i (some (usk, upk)) j).getD
            (keys j)) = fun j ↦ (ost.table j).getD (Function.update keys i (usk, upk) j) := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [hi]
          · simp [Function.update_of_ne hji]
        have hgen_eq : (Finset.univ.filter fun j ↦
            (Function.update ost.table i (some (usk, upk)) j).isSome) =
            insert i (Finset.univ.filter fun j ↦ (ost.table j).isSome) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        rw [hkeys_eq, hgen_eq]
      | some p =>
        have hi_mem : i ∈ Finset.univ.filter (fun j ↦ (ost.table j).isSome) := by
          simp [hi]
        simp only [hi_mem, not_true_eq_false, ↓reduceIte, PMF.bind_bind]
        conv_rhs =>
          rw [PMF.bind_comm (sampleFin fun j : Fin L ↦ D.genKey j pp)
            (A.receive st₁ (.keyGen none))]
        congr 1; funext st₂
        exact runAdaptiveQueries_bind_eq_eager D A pp K fuel st₂ ost
    | keyCorrupt i =>
      dsimp only
      by_cases hcor : i ∈ ost.corrupted
      · simp only [hcor, ↓reduceIte, not_true_eq_false, false_and, PMF.bind_bind]
        conv_rhs =>
          rw [PMF.bind_comm (sampleFin fun j : Fin L ↦ D.genKey j pp)
            (A.receive st₁ (.keyCorrupt none))]
        congr 1; funext st₂
        exact runAdaptiveQueries_bind_eq_eager D A pp K fuel st₂ ost
      · cases hi : ost.table i with
        | none =>
          have hi_not : i ∉ Finset.univ.filter (fun j ↦ (ost.table j).isSome) := by simp [hi]
          simp only [hcor, ↓reduceIte, hi_not, and_false, PMF.bind_bind]
          conv_rhs =>
            rw [PMF.bind_comm (sampleFin fun j : Fin L ↦ D.genKey j pp)
              (A.receive st₁ (.keyCorrupt none))]
          congr 1; funext st₂
          exact runAdaptiveQueries_bind_eq_eager D A pp K fuel st₂ ost
        | some p =>
          have hi_mem : i ∈ Finset.univ.filter (fun j ↦ (ost.table j).isSome) := by simp [hi]
          simp only [hcor, ↓reduceIte, not_false_eq_true, hi_mem, and_self, PMF.bind_bind,
            Option.getD_some]
          conv_rhs =>
            rw [PMF.bind_comm (sampleFin fun j : Fin L ↦ D.genKey j pp)
              (A.receive st₁ (.keyCorrupt (some p.1)))]
          congr 1; funext st₂
          exact runAdaptiveQueries_bind_eq_eager D A pp K fuel st₂
            ⟨ost.table, insert i ost.corrupted⟩

/-- Eager key-sampling characterization of `adaptiveGame D A`. -/
theorem adaptiveGame_eq_eager {L : ℕ} (D : DBEScheme L) (A : AdaptiveAdversary D) :
    adaptiveGame D A =
      D.setup.bind fun pp ↦
      (A.init pp).bind fun st₀ ↦
      (sampleFin fun j : Fin L ↦ D.genKey j pp).bind fun keys ↦
      (runAdaptiveQueriesEager D A keys A.queryBound st₀ ∅ ∅).bind fun res ↦
      match res with
      | none => PMF.uniformOfFintype Bool
      | some (st, gen, cor, Sstar) =>
        if Sstar ⊆ gen \ cor then
          (D.encaps Sstar (fun j _ ↦ (keys j).2) pp).bind fun ⟨ch, ck₀⟩ ↦
          (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
          (PMF.uniformOfFintype Bool).bind fun μ ↦
          (A.guess st ch (if μ then ck₁ else ck₀)).map fun μ' ↦ (μ == μ')
        else
          PMF.uniformOfFintype Bool := by
  rw [adaptiveGame_eq_bind]
  congr 1; funext pp
  congr 1; funext st₀
  rw [runAdaptiveQueries_bind_eq_eager]
  have hempty : (Finset.univ.filter fun _ : Fin L ↦ (none : Option (D.USK × D.UPK)).isSome) = ∅ :=
    by simp
  simp only [Option.getD_none, hempty]
  congr 1; funext keys
  congr 1; funext res
  rcases res with _ | ⟨st, gen, cor, Sstar⟩
  · rfl
  · have hiff : (∀ j ∈ Sstar, (if j ∈ gen then some (keys j) else none).isSome = true ∧
        j ∉ cor) ↔ Sstar ⊆ gen \ cor := by
      simp only [Finset.subset_iff, Finset.mem_sdiff]
      refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
      · obtain ⟨h1, h2⟩ := h j hj
        by_cases hgen : j ∈ gen
        · exact ⟨hgen, h2⟩
        · simp [hgen] at h1
      · obtain ⟨hgen, hcor⟩ := h hj
        simp [hgen, hcor]
    by_cases hsub : Sstar ⊆ gen \ cor
    · have hS : ∀ j ∈ Sstar, (if j ∈ gen then some (keys j) else none).isSome = true ∧ j ∉ cor :=
        hiff.mpr hsub
      dsimp only
      simp only [dite_eq_left hS, hsub, ↓reduceIte]
      have hupk : (fun (j : Fin L) (hj : j ∈ Sstar) ↦
          ((if j ∈ gen then some (keys j) else none).get (hS j hj).1).2) =
          fun j _ ↦ (keys j).2 := by
        funext j hj
        have hgen : j ∈ gen := (Finset.mem_sdiff.mp (hsub hj)).1
        simp [hgen]
      rw [hupk]
    · have hnotS : ¬ ∀ j ∈ Sstar,
          (if j ∈ gen then some (keys j) else none).isSome = true ∧ j ∉ cor :=
        fun h ↦ hsub (hiff.mp h)
      dsimp only
      simp only [dite_eq_right hnotS, hsub, ↓reduceIte]

/-! ### Part 2: Gentry–Waters Reduction (`lem:conv-ss-to-ad` and Adaptive Corollary) -/

/-- Assemble `L` user key pairs for `gwTransform D S` from `2L` underlying `D` key pairs `keysSS`
and selector bits `u : Fin L → Bool`. -/
@[expose] def mkGWKeys {L : ℕ} {USK UPK : Type} (keysSS : Fin (2 * L) → USK × UPK)
    (u : Fin L → Bool) : Fin L → DBEADUserSecretKey USK × DBEADUserPublicKey UPK :=
  fun i ↦
    (⟨if u i then (keysSS (gwSlot L (i, true))).1 else (keysSS (gwSlot L (i, false))).1, u i⟩,
     ⟨(keysSS (gwSlot L (i, false))).2, (keysSS (gwSlot L (i, true))).2⟩)

/-- Pointwise evaluation of `mkGWKeys`. -/
theorem mkGWKeys_apply {L : ℕ} {USK UPK : Type} (keysSS : Fin (2 * L) → USK × UPK)
    (u : Fin L → Bool) (i : Fin L) :
    mkGWKeys keysSS u i =
      (⟨if u i then (keysSS (gwSlot L (i, true))).1 else (keysSS (gwSlot L (i, false))).1, u i⟩,
       ⟨(keysSS (gwSlot L (i, false))).2, (keysSS (gwSlot L (i, true))).2⟩) :=
  rfl

/-- Public-key projection of `mkGWKeys`. -/
theorem mkGWKeys_snd {L : ℕ} {USK UPK : Type} (keysSS : Fin (2 * L) → USK × UPK)
    (u : Fin L → Bool) (i : Fin L) :
    (mkGWKeys keysSS u i).2 =
      ⟨(keysSS (gwSlot L (i, false))).2, (keysSS (gwSlot L (i, true))).2⟩ :=
  rfl

/-- Partition equivalence `Fin L ⊕ Fin L ≃ Fin (2 * L)` sending `inl i ↦ gwSlot L (i, u i)`
(owned/corruptible slots) and `inr i ↦ gwSlot L (i, !(u i))` (semi-static slots `S̃(u)`). -/
@[expose] def gwSplitEquiv {L : ℕ} (u : Fin L → Bool) : Fin L ⊕ Fin L ≃ Fin (2 * L) where
  toFun
    | .inl i => gwSlot L (i, u i)
    | .inr i => gwSlot L (i, !(u i))
  invFun k :=
    let p := (gwSlot L).symm k
    if p.2 = u p.1 then .inl p.1 else .inr p.1
  left_inv x := by
    cases x with
    | inl i => simp
    | inr i => simp
  right_inv k := by
    dsimp only
    set p := (gwSlot L).symm k with hp
    have hkp : gwSlot L p = k := (gwSlot L).apply_symm_apply k
    split_ifs with h <;> dsimp only
    · rw [← h]; exact hkp
    · have hnot : (!u p.1) = p.2 := by cases hp2 : p.2 <;> cases hu : u p.1 <;> simp_all
      rw [hnot]; exact hkp

/-- Splitting `sampleFin` of `Fin (2 * L)` along `gwSplitEquiv u` yields two independent `Fin L`
samplers for the `u`-slots and `!(u)`-slots. -/
theorem sampleFin_gwSplit {L : ℕ} {β : Type} (f : Fin (2 * L) → PMF β)
    (u : Fin L → Bool) :
    sampleFin f =
      (sampleFin fun i : Fin L ↦ f (gwSlot L (i, u i))).bind fun own ↦
      (sampleFin fun i : Fin L ↦ f (gwSlot L (i, !(u i)))).map fun other k ↦
        match (gwSplitEquiv u).symm k with
        | .inl i => own i
        | .inr i => other i := by
  classical
  ext g
  rw [sampleFin_apply, PMF.bind_apply]
  let own₀ : Fin L → β := fun i ↦ g (gwSlot L (i, u i))
  let other₀ : Fin L → β := fun i ↦ g (gwSlot L (i, !(u i)))
  have hrecon : (fun k ↦ match (gwSplitEquiv u).symm k with
      | .inl i => own₀ i | .inr i => other₀ i) = g := by
    funext k
    have h := (gwSplitEquiv u).apply_symm_apply k
    cases hsym : (gwSplitEquiv u).symm k with
    | inl i =>
      dsimp only [own₀]; rw [hsym] at h; exact congrArg g h
    | inr i =>
      dsimp only [other₀]; rw [hsym] at h; exact congrArg g h
  have hinner : ∀ own : Fin L → β,
      ((sampleFin fun i : Fin L ↦ f (gwSlot L (i, !(u i)))).map fun other k ↦
        match (gwSplitEquiv u).symm k with | .inl i => own i | .inr i => other i) g =
      if own = own₀ then sampleFin (fun i : Fin L ↦ f (gwSlot L (i, !(u i)))) other₀ else 0 := by
    intro own
    rw [PMF.map_apply]
    by_cases hown : own = own₀
    · subst hown
      rw [ite_eq_left rfl, tsum_eq_single other₀]
      · rw [ite_eq_left hrecon.symm]
      · intro other hne
        rw [ite_eq_right]
        intro heq
        apply hne
        funext i
        have hi := congrFun heq (gwSlot L (i, !(u i)))
        have hinv : (gwSplitEquiv u).symm (gwSlot L (i, !(u i))) = .inr i :=
          (gwSplitEquiv u).left_inv (.inr i)
        rw [hinv] at hi
        exact hi.symm
    · rw [ite_eq_right hown]
      refine tsum_eq_zero_iff.mpr fun other ↦ ?_
      rw [ite_eq_right]
      intro heq
      apply hown
      funext i
      have hi := congrFun heq (gwSlot L (i, u i))
      have hinv : (gwSplitEquiv u).symm (gwSlot L (i, u i)) = .inl i :=
        (gwSplitEquiv u).left_inv (.inl i)
      rw [hinv] at hi
      exact hi.symm
  simp_rw [hinner]
  rw [tsum_eq_single own₀]
  · rw [ite_eq_left rfl, sampleFin_apply, sampleFin_apply]
    let hsum : Fin L ⊕ Fin L → ℝ≥0∞
      | .inl i => f (gwSlot L (i, u i)) (own₀ i)
      | .inr i => f (gwSlot L (i, !(u i))) (other₀ i)
    have hprod : (∏ i, f (gwSlot L (i, u i)) (own₀ i)) *
        (∏ i, f (gwSlot L (i, !(u i))) (other₀ i)) = ∏ x, hsum x :=
      (Fintype.prod_sum_type hsum).symm
    rw [hprod]
    exact (Fintype.prod_equiv (gwSplitEquiv u) hsum (fun k ↦ f k (g k))
      (fun x ↦ by cases x <;> rfl)).symm
  · intro own hne; rw [ite_eq_right hne, mul_zero]

/-- Factoring `sampleFin` of `(gwTransform D S).genKey` into `keysSS` and `u`. -/
private theorem sampleFin_gwGenKey {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (pp : D.PP) :
    sampleFin (fun i : Fin L ↦ (gwTransform D S).genKey i pp) =
      (sampleFin fun k : Fin (2 * L) ↦ D.genKey k pp).bind fun keysSS ↦
      (PMF.uniformOfFintype (Fin L → Bool)).map fun u ↦ mkGWKeys keysSS u := by
  have h1 : sampleFin (fun i : Fin L ↦ (gwTransform D S).genKey i pp) =
      (sampleFin fun i : Fin L ↦ D.genKey (gwSlot L (i, false)) pp).bind fun k0 ↦
      (sampleFin fun i : Fin L ↦ D.genKey (gwSlot L (i, true)) pp).bind fun k1 ↦
      (sampleFin fun _ : Fin L ↦ PMF.uniformOfFintype Bool).map fun u i ↦
        (⟨if u i then (k1 i).1 else (k0 i).1, u i⟩, ⟨(k0 i).2, (k1 i).2⟩) := by
    have hgen : (fun i : Fin L ↦ (gwTransform D S).genKey i pp) =
        fun i : Fin L ↦
          (D.genKey (gwSlot L (i, false)) pp).bind fun ⟨usk0, upk0⟩ ↦
          (D.genKey (gwSlot L (i, true)) pp).bind fun ⟨usk1, upk1⟩ ↦
          (PMF.uniformOfFintype Bool).map fun u ↦
            (⟨if u then usk1 else usk0, u⟩, ⟨upk0, upk1⟩) :=
      funext fun i ↦ gwTransform_genKey D S i pp
    rw [hgen]
    have hinner : ∀ i : Fin L,
        ((D.genKey (gwSlot L (i, false)) pp).bind fun ⟨usk0, upk0⟩ ↦
          (D.genKey (gwSlot L (i, true)) pp).bind fun ⟨usk1, upk1⟩ ↦
          (PMF.uniformOfFintype Bool).map fun u ↦
            ((⟨if u then usk1 else usk0, u⟩, ⟨upk0, upk1⟩) :
              DBEADUserSecretKey D.USK × DBEADUserPublicKey D.UPK)) =
        (D.genKey (gwSlot L (i, false)) pp).bind fun p0 ↦
          ((D.genKey (gwSlot L (i, true)) pp).bind fun p1 ↦
            (PMF.uniformOfFintype Bool).map fun u ↦ (p1, u)).map fun ⟨p1, u⟩ ↦
            (⟨if u then p1.1 else p0.1, u⟩, ⟨p0.2, p1.2⟩) := by
      intro i
      congr 1; funext ⟨usk0, upk0⟩
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    simp_rw [hinner]
    rw [sampleFin_bind_indep (fun i ↦ D.genKey (gwSlot L (i, false)) pp)
      (fun i ↦ (D.genKey (gwSlot L (i, true)) pp).bind fun p1 ↦
        (PMF.uniformOfFintype Bool).map fun u ↦ (p1, u))
      (fun _ p0 q ↦ ((⟨if q.2 then q.1.1 else p0.1, q.2⟩, ⟨p0.2, q.1.2⟩) :
        DBEADUserSecretKey D.USK × DBEADUserPublicKey D.UPK))]
    congr 1; funext k0
    rw [sampleFin_bind_indep (fun i ↦ D.genKey (gwSlot L (i, true)) pp)
      (fun _ ↦ PMF.uniformOfFintype Bool) (fun _ p1 u ↦ (p1, u)),
      PMF.map_bind]
    congr 1; funext k1
    rw [PMF.map_comp]
    rfl
  rw [h1, sampleFin_uniformOfFintype, sampleFin_gwSplit (fun k ↦ D.genKey k pp) (fun _ ↦ false)]
  simp only [Bool.not_false, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  congr 1; funext k0
  congr 1; funext k1
  congr 1; funext u
  funext i
  have h0 : (gwSplitEquiv (fun _ : Fin L ↦ false)).symm (gwSlot L (i, false)) = .inl i :=
    (gwSplitEquiv (fun _ : Fin L ↦ false)).left_inv (.inl i)
  have h1' : (gwSplitEquiv (fun _ : Fin L ↦ false)).symm (gwSlot L (i, true)) = .inr i :=
    (gwSplitEquiv (fun _ : Fin L ↦ false)).left_inv (.inr i)
  simp only [mkGWKeys, h0, h1']

/-- Monotonicity of `corrupted` during eager adaptive queries. -/
private theorem runAdaptiveQueriesEager_cor_subset {L : ℕ} (D : DBEScheme L)
    (A : AdaptiveAdversary D) (keys : Fin L → D.USK × D.UPK) :
    ∀ (fuel : ℕ) (st : A.State) (gen cor : Finset (Fin L))
      (st' : A.State) (gen' cor' Sstar : Finset (Fin L)),
      runAdaptiveQueriesEager D A keys fuel st gen cor (some (st', gen', cor', Sstar)) ≠ 0 →
      cor ⊆ cor'
  | 0, _, _, _, _, _, _, _, h => by simp [runAdaptiveQueriesEager] at h
  | fuel + 1, st, gen, cor, st', gen', cor', Sstar, h => by
    dsimp only [runAdaptiveQueriesEager] at h
    rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at h
    obtain ⟨⟨q, st₁⟩, -, hq⟩ := h
    cases q with
    | challenge S =>
      simp only [PMF.mem_support_iff, PMF.pure_apply] at hq
      have heq : (st', gen', cor', Sstar) = (st₁, gen, cor, S) := by
        by_contra hne
        exact hq (by simp [hne])
      have hcor : cor' = cor := congrArg (fun t ↦ t.2.2.1) heq
      rw [hcor]
    | keyGen i =>
      dsimp only at hq
      split_ifs at hq
      · rw [PMF.mem_support_bind_iff] at hq
        obtain ⟨st₂, -, hrec⟩ := hq
        exact runAdaptiveQueriesEager_cor_subset D A keys fuel st₂ _ cor st' gen' cor' Sstar
          (by simpa [PMF.mem_support_iff] using hrec)
      · rw [PMF.mem_support_bind_iff] at hq
        obtain ⟨st₂, -, hrec⟩ := hq
        exact runAdaptiveQueriesEager_cor_subset D A keys fuel st₂ _ cor st' gen' cor' Sstar
          (by simpa [PMF.mem_support_iff] using hrec)
    | keyCorrupt i =>
      dsimp only at hq
      split_ifs at hq
      · rw [PMF.mem_support_bind_iff] at hq
        obtain ⟨st₂, -, hrec⟩ := hq
        have hsub := runAdaptiveQueriesEager_cor_subset D A keys fuel st₂ gen (insert i cor)
          st' gen' cor' Sstar (by simpa [PMF.mem_support_iff] using hrec)
        exact Finset.subset_insert i cor |>.trans hsub
      · rw [PMF.mem_support_bind_iff] at hq
        obtain ⟨st₂, -, hrec⟩ := hq
        exact runAdaptiveQueriesEager_cor_subset D A keys fuel st₂ gen cor st' gen' cor' Sstar
          (by simpa [PMF.mem_support_iff] using hrec)

/-- Invariance of `runAdaptiveQueriesEager` for `gwTransform` under modifying `u` outside the final
corrupted set `cor'`: the adversary only ever observes `u i` when `i` is corrupted. -/
private theorem runAdaptiveQueriesEager_gw_congr_u {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (A : AdaptiveAdversary (gwTransform D S))
    (keysSS : Fin (2 * L) → D.USK × D.UPK) (u₁ u₂ : Fin L → Bool) :
    ∀ (fuel : ℕ) (st : A.State) (gen cor : Finset (Fin L))
      (st' : A.State) (gen' cor' Sstar : Finset (Fin L)),
      (∀ i ∈ cor', u₁ i = u₂ i) →
      runAdaptiveQueriesEager (gwTransform D S) A (mkGWKeys keysSS u₁) fuel st gen cor
        (some (st', gen', cor', Sstar)) =
      runAdaptiveQueriesEager (gwTransform D S) A (mkGWKeys keysSS u₂) fuel st gen cor
        (some (st', gen', cor', Sstar))
  | 0, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, st, gen, cor, st', gen', cor', Sstar, hu => by
    dsimp only [runAdaptiveQueriesEager]
    simp only [PMF.bind_apply]
    refine tsum_congr fun ⟨q, st₁⟩ ↦ ?_
    congr 1
    cases q with
    | challenge S => rfl
    | keyGen i =>
      dsimp only
      by_cases hgen : i ∈ gen
      · simp only [hgen, not_true_eq_false, ↓reduceIte, PMF.bind_apply]
        refine tsum_congr fun st₂ ↦ ?_
        congr 1
        exact runAdaptiveQueriesEager_gw_congr_u D S A keysSS u₁ u₂ fuel st₂ gen cor
          st' gen' cor' Sstar hu
      · have hupk : (mkGWKeys keysSS u₁ i).2 = (mkGWKeys keysSS u₂ i).2 := rfl
        simp only [hgen, not_false_eq_true, ↓reduceIte, hupk, PMF.bind_apply]
        refine tsum_congr fun st₂ ↦ ?_
        congr 1
        exact runAdaptiveQueriesEager_gw_congr_u D S A keysSS u₁ u₂ fuel st₂ _ cor
          st' gen' cor' Sstar hu
    | keyCorrupt i =>
      dsimp only
      split_ifs with h
      · by_cases hi : i ∈ cor'
        · have hui : u₁ i = u₂ i := hu i hi
          have husk : (mkGWKeys keysSS u₁ i).1 = (mkGWKeys keysSS u₂ i).1 := by
            simp only [mkGWKeys, hui]
          rw [husk]
          simp only [PMF.bind_apply]
          refine tsum_congr fun st₂ ↦ ?_
          congr 1
          exact runAdaptiveQueriesEager_gw_congr_u D S A keysSS u₁ u₂ fuel st₂ gen (insert i cor)
            st' gen' cor' Sstar hu
        · -- Neither side can reach `cor'` since `insert i cor ⊆ cor'` contradicts `i ∉ cor'`.
          have h0 : ∀ u : Fin L → Bool,
              ((A.receive st₁ (.keyCorrupt (some (mkGWKeys keysSS u i).1))).bind fun st₂ ↦
                runAdaptiveQueriesEager (gwTransform D S) A (mkGWKeys keysSS u) fuel st₂ gen
                  (insert i cor)) (some (st', gen', cor', Sstar)) = 0 := by
            intro u
            rw [PMF.bind_apply]
            refine tsum_eq_zero_iff.mpr fun st₂ ↦ ?_
            refine mul_eq_zero_of_right _ ?_
            by_contra hne
            have hsub := runAdaptiveQueriesEager_cor_subset (gwTransform D S) A
              (mkGWKeys keysSS u) fuel st₂ gen (insert i cor) st' gen' cor' Sstar hne
            exact hi (hsub (Finset.mem_insert_self i cor))
          rw [h0 u₁, h0 u₂]
      · simp only [PMF.bind_apply]
        refine tsum_congr fun st₂ ↦ ?_
        congr 1
        exact runAdaptiveQueriesEager_gw_congr_u D S A keysSS u₁ u₂ fuel st₂ gen cor
          st' gen' cor' Sstar hu

/-- Key Gentry–Waters reparametrization: for any continuation `F st Sstar z`, coupling `z` on `S*`
to `u` (via `z i = xor (u i) (!branch)` on `S*` and fresh `w i` outside `S*`) preserves the exact
game distribution because `u` is unobserved outside `cor` and `S* ∩ cor = ∅`. -/
theorem gw_u_z_reparam {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (A : AdaptiveAdversary (gwTransform D S))
    (st₀ : A.State) (keysSS : Fin (2 * L) → D.USK × D.UPK) (branch : Bool)
    (F : A.State → Finset (Fin L) → (Fin L → Bool) → Game) :
    ((PMF.uniformOfFintype (Fin L → Bool)).bind fun u ↦
      (runAdaptiveQueriesEager (gwTransform D S) A (mkGWKeys keysSS u) A.queryBound st₀ ∅ ∅).bind
        fun res ↦
      match res with
      | none => PMF.uniformOfFintype Bool
      | some (st, gen, cor, Sstar) =>
        if Sstar ⊆ gen \ cor then
          (PMF.uniformOfFintype (Fin L → Bool)).bind fun z ↦ F st Sstar z
        else PMF.uniformOfFintype Bool) =
    ((PMF.uniformOfFintype (Fin L → Bool)).bind fun u ↦
      (runAdaptiveQueriesEager (gwTransform D S) A (mkGWKeys keysSS u) A.queryBound st₀ ∅ ∅).bind
        fun res ↦
      match res with
      | none => PMF.uniformOfFintype Bool
      | some (st, gen, cor, Sstar) =>
        if Sstar ⊆ gen \ cor then
          (PMF.uniformOfFintype (Fin L → Bool)).bind fun w ↦
            F st Sstar (fun i ↦ if i ∈ Sstar then xor (u i) (!branch) else w i)
        else PMF.uniformOfFintype Bool) := by
  ext b
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  conv_rhs => rw [tsum_comm]
  refine tsum_congr fun res ↦ ?_
  rcases res with _ | ⟨st, gen, cor, Sstar⟩
  · rfl
  · by_cases hsub : Sstar ⊆ gen \ cor
    · simp only [hsub, ↓reduceIte, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      let φ : (Fin L → Bool) × (Fin L → Bool) ≃ (Fin L → Bool) × (Fin L → Bool) :=
        { toFun := fun p ↦
            (fun i ↦ if i ∈ Sstar then xor (p.2 i) (!branch) else p.1 i,
             fun i ↦ if i ∈ Sstar then xor (p.1 i) (!branch) else p.2 i)
          invFun := fun p ↦
            (fun i ↦ if i ∈ Sstar then xor (p.2 i) (!branch) else p.1 i,
             fun i ↦ if i ∈ Sstar then xor (p.1 i) (!branch) else p.2 i)
          left_inv := fun ⟨u, w⟩ ↦ by
            ext i <;> dsimp only <;> split_ifs <;> simp
          right_inv := fun ⟨u, w⟩ ↦ by
            ext i <;> dsimp only <;> split_ifs <;> simp }
      refine Fintype.sum_equiv φ _ _ fun ⟨u, w⟩ ↦ ?_
      simp only [φ, Equiv.coe_fn_mk]
      have hu_agree : ∀ i ∈ cor,
          (if i ∈ Sstar then xor (w i) (!branch) else u i) = u i := fun i hic ↦ by
        have hnotS : i ∉ Sstar := fun hiS ↦ (Finset.mem_sdiff.mp (hsub hiS)).2 hic
        simp [hnotS]
      have hrun := runAdaptiveQueriesEager_gw_congr_u D S A keysSS u
        (fun i ↦ if i ∈ Sstar then xor (w i) (!branch) else u i) A.queryBound st₀ ∅ ∅
        st gen cor Sstar (fun i hi ↦ (hu_agree i hi).symm)
      have hz : (fun i ↦ if i ∈ Sstar then
          xor (if i ∈ Sstar then xor (w i) (!branch) else u i) (!branch) else
          if i ∈ Sstar then xor (u i) (!branch) else w i) = w := by
        funext i; split_ifs <;> simp
      rw [hrun, hz]
      simp only [PMF.uniformOfFintype_apply]
    · simp only [hsub, ↓reduceIte]

/-- Shared eager-game body for the five Gentry–Waters hybrids `gwAdGame0`..`gwAdGame4`, controlled
by modes `mode0, mode1 : Fin 3` (`0` = real `D` key, `1` = uniform key encrypting `ck`, `2` =
uniform key encrypting fresh dummy message). -/
@[expose] noncomputable def gwHybridCore {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (A : AdaptiveAdversary (gwTransform D S))
    (mode0 mode1 : Fin 3) : Game :=
  D.setup.bind fun pp ↦
  (A.init pp).bind fun st₀ ↦
  (sampleFin fun k : Fin (2 * L) ↦ D.genKey k pp).bind fun keysSS ↦
  (PMF.uniformOfFintype (Fin L → Bool)).bind fun u ↦
  (runAdaptiveQueriesEager (gwTransform D S) A (mkGWKeys keysSS u) A.queryBound st₀ ∅ ∅).bind
    fun res ↦
  match res with
  | none => PMF.uniformOfFintype Bool
  | some (st, gen, cor, Sstar) =>
    if Sstar ⊆ gen \ cor then
      (PMF.uniformOfFintype (Fin L → Bool)).bind fun z ↦
      let S0 := gwSubset Sstar z false
      let S1 := gwSubset Sstar z true
      (D.encaps S0 (fun k _ ↦ (keysSS k).2) pp).bind fun ⟨ch0, ck0⟩ ↦
      (D.encaps S1 (fun k _ ↦ (keysSS k).2) pp).bind fun ⟨ch1, ck1⟩ ↦
      (PMF.uniformOfFintype D.CK).bind fun ck ↦
      (PMF.uniformOfFintype D.CK).bind fun rk0 ↦
      (PMF.uniformOfFintype D.CK).bind fun rk1 ↦
      (PMF.uniformOfFintype D.CK).bind fun d0 ↦
      (PMF.uniformOfFintype D.CK).bind fun d1 ↦
      let key0 := if mode0 = 0 then ck0 else rk0
      let msg0 := if mode0 = 2 then d0 else ck
      let key1 := if mode1 = 0 then ck1 else rk1
      let msg1 := if mode1 = 2 then d1 else ck
      (S.encrypt key0 msg0).bind fun ct0 ↦
      (S.encrypt key1 msg1).bind fun ct1 ↦
      (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
      (PMF.uniformOfFintype Bool).bind fun μ ↦
      (A.guess st ⟨ch0, ch1, ct0, ct1, z⟩ (if μ then ck₁ else ck)).map fun μ' ↦ (μ == μ')
    else
      PMF.uniformOfFintype Bool

/-- **Hybrid 0** (= real adaptive game for `gwTransform D S`). -/
noncomputable abbrev gwAdGame0 {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (A : AdaptiveAdversary (gwTransform D S)) : Game :=
  gwHybridCore D S A 0 0

/-- **Hybrid 1** (`ct0` encrypted under random `rk0`). -/
noncomputable abbrev gwAdGame1 {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (A : AdaptiveAdversary (gwTransform D S)) : Game :=
  gwHybridCore D S A 1 0

/-- **Hybrid 2** (`ct0` encrypts independent dummy message `d0`). -/
noncomputable abbrev gwAdGame2 {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (A : AdaptiveAdversary (gwTransform D S)) : Game :=
  gwHybridCore D S A 2 0

/-- **Hybrid 3** (`ct1` encrypted under random `rk1`). -/
noncomputable abbrev gwAdGame3 {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (A : AdaptiveAdversary (gwTransform D S)) : Game :=
  gwHybridCore D S A 2 1

/-- **Hybrid 4** (both `ct0` and `ct1` encrypt independent dummy messages; advantage = `0`). -/
noncomputable abbrev gwAdGame4 {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (A : AdaptiveAdversary (gwTransform D S)) : Game :=
  gwHybridCore D S A 2 2

/-- Expansion of `gwHybridCore` as nested experiment binds. -/
theorem gwHybridCore_eq_bind {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (A : AdaptiveAdversary (gwTransform D S))
    (mode0 mode1 : Fin 3) :
    gwHybridCore D S A mode0 mode1 =
      D.setup.bind fun pp ↦
      (A.init pp).bind fun st₀ ↦
      (sampleFin fun k : Fin (2 * L) ↦ D.genKey k pp).bind fun keysSS ↦
      (PMF.uniformOfFintype (Fin L → Bool)).bind fun u ↦
      (runAdaptiveQueriesEager (gwTransform D S) A (mkGWKeys keysSS u) A.queryBound st₀ ∅ ∅).bind
        fun res ↦
      match res with
      | none => PMF.uniformOfFintype Bool
      | some (st, gen, cor, Sstar) =>
        if Sstar ⊆ gen \ cor then
          (PMF.uniformOfFintype (Fin L → Bool)).bind fun z ↦
          let S0 := gwSubset Sstar z false
          let S1 := gwSubset Sstar z true
          (D.encaps S0 (fun k _ ↦ (keysSS k).2) pp).bind fun ⟨ch0, ck0⟩ ↦
          (D.encaps S1 (fun k _ ↦ (keysSS k).2) pp).bind fun ⟨ch1, ck1⟩ ↦
          (PMF.uniformOfFintype D.CK).bind fun ck ↦
          (PMF.uniformOfFintype D.CK).bind fun rk0 ↦
          (PMF.uniformOfFintype D.CK).bind fun rk1 ↦
          (PMF.uniformOfFintype D.CK).bind fun d0 ↦
          (PMF.uniformOfFintype D.CK).bind fun d1 ↦
          let key0 := if mode0 = 0 then ck0 else rk0
          let msg0 := if mode0 = 2 then d0 else ck
          let key1 := if mode1 = 0 then ck1 else rk1
          let msg1 := if mode1 = 2 then d1 else ck
          (S.encrypt key0 msg0).bind fun ct0 ↦
          (S.encrypt key1 msg1).bind fun ct1 ↦
          (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
          (PMF.uniformOfFintype Bool).bind fun μ ↦
          (A.guess st ⟨ch0, ch1, ct0, ct1, z⟩ (if μ then ck₁ else ck)).map fun μ' ↦ (μ == μ')
        else
          PMF.uniformOfFintype Bool :=
  rfl

/-- Characterization of `gwAdGame0` in terms of `gwHybridCore`. -/
theorem gwAdGame0_eq_core {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (A : AdaptiveAdversary (gwTransform D S)) :
    gwAdGame0 D S A = gwHybridCore D S A 0 0 :=
  rfl

/-- Characterization of `gwAdGame1` in terms of `gwHybridCore`. -/
theorem gwAdGame1_eq_core {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (A : AdaptiveAdversary (gwTransform D S)) :
    gwAdGame1 D S A = gwHybridCore D S A 1 0 :=
  rfl

/-- Characterization of `gwAdGame2` in terms of `gwHybridCore`. -/
theorem gwAdGame2_eq_core {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (A : AdaptiveAdversary (gwTransform D S)) :
    gwAdGame2 D S A = gwHybridCore D S A 2 0 :=
  rfl

/-- Characterization of `gwAdGame3` in terms of `gwHybridCore`. -/
theorem gwAdGame3_eq_core {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (A : AdaptiveAdversary (gwTransform D S)) :
    gwAdGame3 D S A = gwHybridCore D S A 2 1 :=
  rfl

/-- Hybrid 0 equals the real adaptive game `adaptiveGame (gwTransform D S) A`. -/
theorem gwAdGame0_eq_adaptiveGame {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (A : AdaptiveAdversary (gwTransform D S)) :
    gwAdGame0 D S A = adaptiveGame (gwTransform D S) A := by
  rw [adaptiveGame_eq_eager]
  dsimp only [gwAdGame0, gwHybridCore]
  congr 1; funext pp
  congr 1; funext st₀
  rw [sampleFin_gwGenKey D S pp]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  congr 1; funext keysSS
  congr 1; funext u
  congr 1; funext res
  rcases res with _ | ⟨st, gen, cor, Sstar⟩
  · rfl
  · by_cases hsub : Sstar ⊆ gen \ cor
    · simp only [hsub, ↓reduceIte, PMF.bind_const]
      congr 1; funext z
      have hproj : ∀ br : Bool,
          gwProjectUPKs Sstar z br (fun j _ ↦ (mkGWKeys keysSS u j).2) =
            fun k _ ↦ (keysSS k).2 := by
        intro br; funext k hk
        rw [gwProjectUPKs_apply_total]
        dsimp only [mkGWKeys]
        set p := (gwSlot L).symm k with hp
        have hkp : gwSlot L p = k := (gwSlot L).apply_symm_apply k
        cases hb : p.2
        · rw [DBEADUserPublicKey.getSlot_false]; simp [← hb, hkp]
        · rw [DBEADUserPublicKey.getSlot_true]; simp [← hb, hkp]
      rw [hproj false, hproj true]
      congr 1; funext ⟨ch0, ck0⟩
      congr 1; funext ⟨ch1, ck1⟩
      congr 1; funext ck
      simp only [Fin.reduceEq, ↓reduceIte, PMF.bind_const]
    · simp only [hsub, ↓reduceIte]

/-- Hybrid 4 outputs a fair coin (zero guessing advantage). -/
theorem gwAdGame4_eq_uniform {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (A : AdaptiveAdversary (gwTransform D S)) :
    gwAdGame4 D S A = PMF.uniformOfFintype Bool := by
  dsimp only [gwAdGame4, gwHybridCore]
  have hinner : ∀ (st : A.State) (ch : DBEADHeader D.CH CT L),
      ((PMF.uniformOfFintype D.CK).bind fun ck ↦
        (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
        (PMF.uniformOfFintype Bool).bind fun μ ↦
        (A.guess st ch (if μ then ck₁ else ck)).map fun μ' ↦ (μ == μ')) =
      PMF.uniformOfFintype Bool := by
    intro st ch
    conv_lhs =>
      arg 2; ext ck
      rw [PMF.bind_comm (PMF.uniformOfFintype D.CK) (PMF.uniformOfFintype Bool)]
    rw [PMF.bind_comm (PMF.uniformOfFintype D.CK) (PMF.uniformOfFintype Bool)]
    have hμ : ∀ μ : Bool,
        ((PMF.uniformOfFintype D.CK).bind fun ck ↦
          (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
          (A.guess st ch (if μ then ck₁ else ck)).map fun μ' ↦ (μ == μ')) =
        ((PMF.uniformOfFintype D.CK).bind fun k ↦ A.guess st ch k).map fun μ' ↦ (μ' == μ) := by
      intro μ; cases μ
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_const, PMF.map_bind]
        congr 1; funext ck; congr 1; funext μ'; exact Bool.beq_comm
      · simp only [↓reduceIte, PMF.bind_const, PMF.map_bind]
        congr 1; funext ck₁; congr 1; funext μ'; exact Bool.beq_comm
    simp_rw [hμ]
    exact Game.uniform_bool_bind_map_beq_const _
  have hbranch : ∀ (pp : D.PP) (keysSS : Fin (2 * L) → D.USK × D.UPK)
      (st : A.State) (Sstar : Finset (Fin L)),
      ((PMF.uniformOfFintype (Fin L → Bool)).bind fun z ↦
        (D.encaps (gwSubset Sstar z false) (fun k _ ↦ (keysSS k).2) pp).bind fun ⟨ch0, _⟩ ↦
        (D.encaps (gwSubset Sstar z true) (fun k _ ↦ (keysSS k).2) pp).bind fun ⟨ch1, _⟩ ↦
        (PMF.uniformOfFintype D.CK).bind fun ck ↦
        (PMF.uniformOfFintype D.CK).bind fun rk0 ↦
        (PMF.uniformOfFintype D.CK).bind fun rk1 ↦
        (PMF.uniformOfFintype D.CK).bind fun d0 ↦
        (PMF.uniformOfFintype D.CK).bind fun d1 ↦
        (S.encrypt rk0 d0).bind fun ct0 ↦
        (S.encrypt rk1 d1).bind fun ct1 ↦
        (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
        (PMF.uniformOfFintype Bool).bind fun μ ↦
        (A.guess st ⟨ch0, ch1, ct0, ct1, z⟩ (if μ then ck₁ else ck)).map fun μ' ↦ (μ == μ')) =
      PMF.uniformOfFintype Bool := by
    intro pp keysSS st Sstar
    have hpull : ∀ (ch0 ch1 : D.CH) (z : Fin L → Bool),
        ((PMF.uniformOfFintype D.CK).bind fun ck ↦
          (PMF.uniformOfFintype D.CK).bind fun rk0 ↦
          (PMF.uniformOfFintype D.CK).bind fun rk1 ↦
          (PMF.uniformOfFintype D.CK).bind fun d0 ↦
          (PMF.uniformOfFintype D.CK).bind fun d1 ↦
          (S.encrypt rk0 d0).bind fun ct0 ↦
          (S.encrypt rk1 d1).bind fun ct1 ↦
          (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
          (PMF.uniformOfFintype Bool).bind fun μ ↦
          (A.guess st ⟨ch0, ch1, ct0, ct1, z⟩ (if μ then ck₁ else ck)).map fun μ' ↦ (μ == μ')) =
        PMF.uniformOfFintype Bool := by
      intro ch0 ch1 z
      have hbind_eq_unif : ∀ {α : Type} (p : PMF α) (f : α → Game),
          (∀ a, f a = PMF.uniformOfFintype Bool) → p.bind f = PMF.uniformOfFintype Bool := by
        intro α p f hf
        rw [show f = fun _ ↦ PMF.uniformOfFintype Bool from funext hf, PMF.bind_const]
      rw [PMF.bind_comm (PMF.uniformOfFintype D.CK) (PMF.uniformOfFintype D.CK)]
      refine hbind_eq_unif _ _ fun rk0 ↦ ?_
      rw [PMF.bind_comm (PMF.uniformOfFintype D.CK) (PMF.uniformOfFintype D.CK)]
      refine hbind_eq_unif _ _ fun rk1 ↦ ?_
      rw [PMF.bind_comm (PMF.uniformOfFintype D.CK) (PMF.uniformOfFintype D.CK)]
      refine hbind_eq_unif _ _ fun d0 ↦ ?_
      rw [PMF.bind_comm (PMF.uniformOfFintype D.CK) (PMF.uniformOfFintype D.CK)]
      refine hbind_eq_unif _ _ fun d1 ↦ ?_
      rw [PMF.bind_comm (PMF.uniformOfFintype D.CK) (S.encrypt rk0 d0)]
      refine hbind_eq_unif _ _ fun ct0 ↦ ?_
      rw [PMF.bind_comm (PMF.uniformOfFintype D.CK) (S.encrypt rk1 d1)]
      refine hbind_eq_unif _ _ fun ct1 ↦ hinner st ⟨ch0, ch1, ct0, ct1, z⟩
    simp_rw [hpull, PMF.bind_const]
  simp only [Fin.reduceEq, ↓reduceIte]
  have hres : ∀ (pp : D.PP) (keysSS : Fin (2 * L) → D.USK × D.UPK)
      (res : Option (A.State × Finset (Fin L) × Finset (Fin L) × Finset (Fin L))),
      (match res with
        | none => PMF.uniformOfFintype Bool
        | some (st, gen, cor, Sstar) =>
          if Sstar ⊆ gen \ cor then
            (PMF.uniformOfFintype (Fin L → Bool)).bind fun z ↦
            (D.encaps (gwSubset Sstar z false) (fun k _ ↦ (keysSS k).2) pp).bind fun ⟨ch0, _⟩ ↦
            (D.encaps (gwSubset Sstar z true) (fun k _ ↦ (keysSS k).2) pp).bind fun ⟨ch1, _⟩ ↦
            (PMF.uniformOfFintype D.CK).bind fun ck ↦
            (PMF.uniformOfFintype D.CK).bind fun rk0 ↦
            (PMF.uniformOfFintype D.CK).bind fun rk1 ↦
            (PMF.uniformOfFintype D.CK).bind fun d0 ↦
            (PMF.uniformOfFintype D.CK).bind fun d1 ↦
            (S.encrypt rk0 d0).bind fun ct0 ↦
            (S.encrypt rk1 d1).bind fun ct1 ↦
            (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
            (PMF.uniformOfFintype Bool).bind fun μ ↦
            (A.guess st ⟨ch0, ch1, ct0, ct1, z⟩ (if μ then ck₁ else ck)).map fun μ' ↦ (μ == μ')
          else PMF.uniformOfFintype Bool) = PMF.uniformOfFintype Bool := by
    intro pp keysSS res
    rcases res with _ | ⟨st, gen, cor, Sstar⟩
    · rfl
    · simp only [hbranch, ite_self]
  simp_rw [hres, PMF.bind_const]


/-- Explicit OMI SKE reduction `gwSKEReduction D S branch A`: `branch = false` interpolates
`gwAdGame1 ↔ gwAdGame2`, and `branch = true` interpolates `gwAdGame3 ↔ gwAdGame4`. -/
@[expose] noncomputable def gwSKEReduction {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (branch : Bool) (A : AdaptiveAdversary (gwTransform D S)) :
    OMIAdversary S where
  State := Option (A.State × D.CH × D.CH × CT × (Fin L → Bool) × D.CK × D.CK × Bool)
  choose :=
    D.setup.bind fun pp ↦
    (A.init pp).bind fun st₀ ↦
    (sampleFin fun k : Fin (2 * L) ↦ D.genKey k pp).bind fun keysSS ↦
    (PMF.uniformOfFintype (Fin L → Bool)).bind fun u ↦
    (runAdaptiveQueriesEager (gwTransform D S) A (mkGWKeys keysSS u) A.queryBound st₀ ∅ ∅).bind
      fun res ↦
    match res with
    | none =>
      let dummy : D.CK := Classical.choice D.nonemptyCK
      PMF.pure ((dummy, dummy), none)
    | some (st, gen, cor, Sstar) =>
      if Sstar ⊆ gen \ cor then
        (PMF.uniformOfFintype (Fin L → Bool)).bind fun z ↦
        (D.encaps (gwSubset Sstar z false) (fun k _ ↦ (keysSS k).2) pp).bind fun ⟨ch0, _⟩ ↦
        (D.encaps (gwSubset Sstar z true) (fun k _ ↦ (keysSS k).2) pp).bind fun ⟨ch1, ck1⟩ ↦
        (PMF.uniformOfFintype D.CK).bind fun ck ↦
        (PMF.uniformOfFintype D.CK).bind fun rk0 ↦
        (PMF.uniformOfFintype D.CK).bind fun d_chal ↦
        (PMF.uniformOfFintype D.CK).bind fun d0 ↦
        (S.encrypt (if branch then rk0 else ck1) (if branch then d0 else ck)).bind fun ct_other ↦
        (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
        (PMF.uniformOfFintype Bool).map fun μ ↦
          ((ck, d_chal), some (st, ch0, ch1, ct_other, z, ck, ck₁, μ))
      else
        let dummy : D.CK := Classical.choice D.nonemptyCK
        PMF.pure ((dummy, dummy), none)
  guess st ct_chal :=
    match st with
    | none => PMF.uniformOfFintype Bool
    | some (stA, ch0, ch1, ct_other, z, ck, ck₁, μ) =>
      let ch : DBEADHeader D.CH CT L :=
        if branch then ⟨ch0, ch1, ct_other, ct_chal, z⟩
        else ⟨ch0, ch1, ct_chal, ct_other, z⟩
      (A.guess stA ch (if μ then ck₁ else ck)).map fun μ' ↦ (μ == μ')

/-- Exact distinguishing characterization of `gwSKEReduction`:
- `branch = false`: `Game.advantage (gwAdGame1 D S A) (gwAdGame2 D S A) = 2 * Adv^{OMI}(B_{SKE,0})`;
- `branch = true`: `Game.advantage (gwAdGame3 D S A) (gwAdGame4 D S A) = 2 * Adv^{OMI}(B_{SKE,1})`.
Requires `S.genKey = PMF.uniformOfFintype D.CK` and `∀ m₀ m₁, S.validChallenge m₀ m₁ = true`. -/
theorem advantage_gwSKEReduction {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (branch : Bool) (A : AdaptiveAdversary (gwTransform D S))
    (hS_key : S.genKey = PMF.uniformOfFintype D.CK)
    (hS_valid : ∀ m₀ m₁ : D.CK, S.validChallenge m₀ m₁ = true) :
    Game.advantage
      (if branch then gwAdGame3 D S A else gwAdGame1 D S A)
      (if branch then gwAdGame4 D S A else gwAdGame2 D S A) =
    2 * omiAdvantage S (gwSKEReduction D S branch A) := by
  let g : Bool → Game := fun ν ↦
    if ν then (if branch then gwAdGame4 D S A else gwAdGame2 D S A)
    else (if branch then gwAdGame3 D S A else gwAdGame1 D S A)
  have hmain : omiGame S (gwSKEReduction D S branch A) =
      (PMF.uniformOfFintype Bool).bind fun ν ↦ (g ν).map fun ν' ↦ (ν' == ν) := by
    rw [omiGame_eq_bind]
    simp only [hS_key, hS_valid, ↓reduceIte]
    rw [PMF.bind_comm (PMF.uniformOfFintype D.CK) (gwSKEReduction D S branch A).choose]
    have hpull_ν :
        ((gwSKEReduction D S branch A).choose.bind fun ⟨⟨m₀, m₁⟩, st⟩ ↦
          (PMF.uniformOfFintype D.CK).bind fun k ↦
          (PMF.uniformOfFintype Bool).bind fun ν ↦
          (S.encrypt k (if ν then m₁ else m₀)).bind fun ct ↦
          ((gwSKEReduction D S branch A).guess st ct).map fun ν' ↦ (ν == ν')) =
        (PMF.uniformOfFintype Bool).bind fun ν ↦
        ((gwSKEReduction D S branch A).choose.bind fun ⟨⟨m₀, m₁⟩, st⟩ ↦
          (PMF.uniformOfFintype D.CK).bind fun k ↦
          (S.encrypt k (if ν then m₁ else m₀)).bind fun ct ↦
          (gwSKEReduction D S branch A).guess st ct).map fun ν' ↦ (ν' == ν) := by
      have hcomm : ∀ (p : (D.CK × D.CK) × (gwSKEReduction D S branch A).State),
          ((PMF.uniformOfFintype D.CK).bind fun k ↦
            (PMF.uniformOfFintype Bool).bind fun ν ↦
            (S.encrypt k (if ν then p.1.2 else p.1.1)).bind fun ct ↦
            ((gwSKEReduction D S branch A).guess p.2 ct).map fun ν' ↦ (ν == ν')) =
          (PMF.uniformOfFintype Bool).bind fun ν ↦
            ((PMF.uniformOfFintype D.CK).bind fun k ↦
              (S.encrypt k (if ν then p.1.2 else p.1.1)).bind fun ct ↦
              (gwSKEReduction D S branch A).guess p.2 ct).map fun ν' ↦ (ν' == ν) := by
        rintro ⟨⟨m₀, m₁⟩, st⟩
        rw [PMF.bind_comm (PMF.uniformOfFintype D.CK) (PMF.uniformOfFintype Bool)]
        congr 1; funext ν
        simp only [PMF.map_bind]
        congr 1; funext k; congr 1; funext ct; congr 1; funext ν'
        exact Bool.beq_comm
      simp_rw [hcomm]
      rw [PMF.bind_comm (gwSKEReduction D S branch A).choose (PMF.uniformOfFintype Bool)]
      congr 1; funext ν
      rw [PMF.map_bind]
    rw [hpull_ν]
    congr 1; funext ν
    congr 1
    have hg : g ν = gwHybridCore D S A
        (if branch then 2 else if ν then 2 else 1)
        (if branch then (if ν then 2 else 1) else 0) := by
      dsimp only [g, gwAdGame1, gwAdGame2, gwAdGame3, gwAdGame4]
      cases branch <;> cases ν <;> rfl
    rw [hg]
    dsimp only [gwSKEReduction, gwHybridCore]
    simp only [PMF.bind_bind]
    congr 1; funext pp
    congr 1; funext st₀
    congr 1; funext keysSS
    congr 1; funext u
    congr 1; funext res
    rcases res with _ | ⟨st, gen, cor, Sstar⟩
    · simp only [PMF.pure_bind, PMF.bind_const]
    · by_cases hsub : Sstar ⊆ gen \ cor
      · simp only [hsub, ↓reduceIte, PMF.bind_bind, PMF.bind_map, Function.comp_def]
        congr 1; funext z
        congr 1; funext ⟨ch0, ck0⟩
        congr 1; funext ⟨ch1, ck1⟩
        congr 1; funext ck
        cases branch <;> cases ν
        · -- `branch = false, ν = false` (`gwAdGame1`)
          simp only [Bool.false_eq_true, ↓reduceIte, Fin.reduceEq, PMF.bind_const]
          conv_lhs =>
            arg 2; ext ct1; arg 2; ext ck₁
            rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
          conv_lhs =>
            arg 2; ext ct1
            rw [PMF.bind_comm (PMF.uniformOfFintype D.CK)]
          rw [PMF.bind_comm (S.encrypt ck1 ck)]
          congr 1; funext k
          conv_lhs =>
            arg 2; ext ct1; arg 2; ext ck₁
            rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
          conv_lhs =>
            arg 2; ext ct1
            rw [PMF.bind_comm (PMF.uniformOfFintype D.CK)]
          rw [PMF.bind_comm (S.encrypt ck1 ck)]
        · -- `branch = false, ν = true` (`gwAdGame2`)
          simp only [Bool.false_eq_true, ↓reduceIte, Fin.reduceEq, PMF.bind_const]
          conv_lhs =>
            arg 2; ext d0; arg 2; ext ct1; arg 2; ext ck₁
            rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
          conv_lhs =>
            arg 2; ext d0; arg 2; ext ct1
            rw [PMF.bind_comm (PMF.uniformOfFintype D.CK)]
          conv_lhs =>
            arg 2; ext d0
            rw [PMF.bind_comm (S.encrypt ck1 ck)]
          rw [PMF.bind_comm (PMF.uniformOfFintype D.CK)]
          congr 1; funext k; congr 1; funext d0
          conv_lhs =>
            arg 2; ext ct1; arg 2; ext ck₁
            rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
          conv_lhs =>
            arg 2; ext ct1
            rw [PMF.bind_comm (PMF.uniformOfFintype D.CK)]
          rw [PMF.bind_comm (S.encrypt ck1 ck)]
        · -- `branch = true, ν = false` (`gwAdGame3`)
          simp only [Bool.false_eq_true, ↓reduceIte, Fin.reduceEq, PMF.bind_const]
          congr 1; funext rk0
          conv_lhs =>
            arg 2; ext d0; arg 2; ext ct0; arg 2; ext ck₁
            rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
          conv_lhs =>
            arg 2; ext d0; arg 2; ext ct0
            rw [PMF.bind_comm (PMF.uniformOfFintype D.CK)]
          conv_lhs =>
            arg 2; ext d0
            rw [PMF.bind_comm (S.encrypt rk0 d0)]
          rw [PMF.bind_comm (PMF.uniformOfFintype D.CK)]
          congr 1; funext rk1; congr 1; funext d0; congr 1; funext ct0
          conv_lhs =>
            arg 2; ext ck₁
            rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
          rw [PMF.bind_comm (PMF.uniformOfFintype D.CK)]
        · -- `branch = true, ν = true` (`gwAdGame4`)
          simp only [↓reduceIte, Fin.reduceEq]
          congr 1; funext rk0
          conv_lhs =>
            arg 2; ext d1; arg 2; ext d0; arg 2; ext ct0; arg 2; ext ck₁
            rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
          conv_lhs =>
            arg 2; ext d1; arg 2; ext d0; arg 2; ext ct0
            rw [PMF.bind_comm (PMF.uniformOfFintype D.CK)]
          conv_lhs =>
            arg 2; ext d1; arg 2; ext d0
            rw [PMF.bind_comm (S.encrypt rk0 d0)]
          conv_lhs =>
            arg 2; ext d1
            rw [PMF.bind_comm (PMF.uniformOfFintype D.CK)]
          rw [PMF.bind_comm (PMF.uniformOfFintype D.CK)]
          congr 1; funext rk1
          rw [PMF.bind_comm (PMF.uniformOfFintype D.CK)]
          congr 1; funext d0; congr 1; funext d1; congr 1; funext ct0
          conv_lhs =>
            arg 2; ext ck₁
            rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
          rw [PMF.bind_comm (PMF.uniformOfFintype D.CK)]
      · simp only [hsub, ↓reduceIte, PMF.pure_bind, PMF.bind_const]
  rw [omiAdvantage_eq_guessingAdvantage, hmain]
  exact Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq g

end Papers.arxiv_2505_17527

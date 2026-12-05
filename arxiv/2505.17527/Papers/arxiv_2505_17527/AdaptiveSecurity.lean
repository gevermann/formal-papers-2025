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


public import Papers.arxiv_2505_17527.AdaptiveHybrids
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive and Active-Adaptive Security Reductions and Non-Vacuity Witnesses

This module completes the generic security conversions of Section 3.2 and the adaptive /
active-adaptive security corollaries of Section 5 of Kwangsu Lee, *Adaptively Secure Distributed
Broadcast Encryption with Linear-Size Public Parameters* (`arXiv:2505.17527`):

* **Lemma `lem:conv-ss-to-ad`** (`main.tex:536-539`, Gentry–Waters / Kolonelos–Mahloujifar–Waters):
  semi-static reduction `gwSSReduction` (`advantage_gwSSReduction`) combined with
  `advantage_gwSKEReduction` yields `gwTransform_adaptiveAdvantage_le`,
  `gwTransform_adaptivelySecure`, and `exists_adaptivelySecure_of_semiStaticallySecure`.
* **Corollary (Adaptive Security)** (`main.tex:1096-1099`): `dbeAD` is adaptively secure under
  SD, GSD, and OMI security of `S` (`dbeAD_adaptiveAdvantage_le`, `dbeAD_adaptivelySecure`).
* **Lemma `lem:conv-ad-to-aa`** (`main.tex:591-594`): exact zero-loss reduction from
  active-adaptive security to adaptive security (`aaToAdReduction`,
  `activeAdaptiveGame_eq_adaptiveGame_aaToAdReduction`,
  `activeAdaptivelySecure_of_adaptivelySecure`).
* **Corollary (Active-Adaptive Security)** (`main.tex:1104-1107`): `dbeAD` is active-adaptively
  secure (`dbeAD_activeAdaptiveAdvantage_le`, `dbeAD_activeAdaptivelySecure`).
* **Joint non-degenerate non-vacuity witnesses** (`canonicalAsymptoticDBEParams`,
  `dbeSS_dbeAD_joint_nonvacuity`): explicit infinite parameter family satisfying
  `AsymptoticDBEParams`, correctness of `dbeSS` and `dbeAD`, and OMI security of `otpSKE`.

## Main definitions

* `Papers.arxiv_2505_17527.gwSSReduction`: semi-static reduction for the Gentry–Waters transform.
* `Papers.arxiv_2505_17527.aaToAdReduction`: exact active-adaptive to adaptive reduction.
* `Papers.arxiv_2505_17527.canonicalAsymptoticDBEParams`: infinite non-degenerate instance of
  `AsymptoticDBEParams`.

## Main results

* `Papers.arxiv_2505_17527.advantage_gwSSReduction`, `gwTransform_adaptiveAdvantage_le`,
  `gwTransform_adaptivelySecure`, `exists_adaptivelySecure_of_semiStaticallySecure`:
  Lemma `lem:conv-ss-to-ad`.
* `Papers.arxiv_2505_17527.dbeAD_adaptiveAdvantage_le`, `dbeAD_adaptivelySecure`: Corollary
  (Adaptive Security).
* `Papers.arxiv_2505_17527.activeAdaptiveGame_eq_adaptiveGame_aaToAdReduction`,
  `activeAdaptiveAdvantage_eq_adaptiveAdvantage`, `activeAdaptivelySecure_of_adaptivelySecure`:
  Lemma `lem:conv-ad-to-aa`.
* `Papers.arxiv_2505_17527.dbeAD_activeAdaptiveAdvantage_le`, `dbeAD_activeAdaptivelySecure`:
  Corollary (Active-Adaptive Security).
* `Papers.arxiv_2505_17527.dbeSS_dbeAD_joint_nonvacuity`: joint non-degenerate non-vacuity
  witness for the paper's parameter families and constructions.
-/

public section

namespace Papers.arxiv_2505_17527

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-- Explicit semi-static reduction `gwSSReduction D S branch A` for the Gentry–Waters transform:
`branch = false` interpolates `gwAdGame0 ↔ gwAdGame1`, and `branch = true` interpolates
`gwAdGame2 ↔ gwAdGame3` (`lem:conv-ss-to-ad`, `main.tex:536-539`). -/
@[expose] noncomputable def gwSSReduction {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (branch : Bool) (A : AdaptiveAdversary (gwTransform D S)) :
    SemiStaticAdversary D where
  State₁ := Fin L → Bool
  State₂ := Option (A.State × D.CH × CT × (Fin L → Bool) × D.CK × D.CK × Bool)
  init :=
    (PMF.uniformOfFintype (Fin L → Bool)).map fun u ↦
      (Finset.univ.image fun i : Fin L ↦ gwSlot L (i, !(u i)), u)
  challenge u pp upksStilde :=
    (A.init pp).bind fun st₀ ↦
    (sampleFin fun i : Fin L ↦ D.genKey (gwSlot L (i, u i)) pp).bind fun ownKeys ↦
    let keysAD : Fin L → DBEADUserSecretKey D.USK × DBEADUserPublicKey D.UPK := fun i ↦
      let otherUPK := (upksStilde (gwSlot L (i, !(u i)))).getD (ownKeys i).2
      let upk : DBEADUserPublicKey D.UPK :=
        if u i then ⟨otherUPK, (ownKeys i).2⟩ else ⟨(ownKeys i).2, otherUPK⟩
      (⟨(ownKeys i).1, u i⟩, upk)
    (runAdaptiveQueriesEager (gwTransform D S) A keysAD A.queryBound st₀ ∅ ∅).bind fun res ↦
    match res with
    | none => PMF.pure (∅, none)
    | some (st, gen, cor, Sstar) =>
      if Sstar ⊆ gen \ cor then
        (PMF.uniformOfFintype (Fin L → Bool)).bind fun w ↦
        let z : Fin L → Bool := fun i ↦ if i ∈ Sstar then xor (u i) (!branch) else w i
        let S_chal := gwSubset Sstar z branch
        let S_other := gwSubset Sstar z (!branch)
        let upksOther : (k : Fin (2 * L)) → k ∈ S_other → D.UPK :=
          gwProjectUPKs Sstar z (!branch) (fun j _ ↦ (keysAD j).2)
        (D.encaps S_other upksOther pp).bind fun ⟨ch_other, ck_other⟩ ↦
        (PMF.uniformOfFintype D.CK).bind fun ck ↦
        (PMF.uniformOfFintype D.CK).bind fun rk0 ↦
        (PMF.uniformOfFintype D.CK).bind fun d0 ↦
        (S.encrypt (if branch then rk0 else ck_other) (if branch then d0 else ck)).bind
          fun ct_other ↦
        (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
        (PMF.uniformOfFintype Bool).map fun μ ↦
          (S_chal, some (st, ch_other, ct_other, z, ck, ck₁, μ))
      else
        PMF.pure (∅, none)
  guess st₂ ch_chal ck_chal :=
    match st₂ with
    | none => PMF.uniformOfFintype Bool
    | some (st, ch_other, ct_other, z, ck, ck₁, μ) =>
      (S.encrypt ck_chal ck).bind fun ct_chal ↦
      let ch : DBEADHeader D.CH CT L :=
        if branch then ⟨ch_other, ch_chal, ct_other, ct_chal, z⟩
        else ⟨ch_chal, ch_other, ct_chal, ct_other, z⟩
      (A.guess st ch (if μ then ck₁ else ck)).map fun μ' ↦ (μ == μ')

/-- Exact distinguishing characterization of `gwSSReduction`:
- `branch = false`: `Game.advantage (gwAdGame0 D S A) (gwAdGame1 D S A) = 2 * Adv^{SS}(B_0)`;
- `branch = true`: `Game.advantage (gwAdGame2 D S A) (gwAdGame3 D S A) = 2 * Adv^{SS}(B_1)`. -/
theorem advantage_gwSSReduction {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (branch : Bool) (A : AdaptiveAdversary (gwTransform D S)) :
    Game.advantage
      (if branch then gwAdGame2 D S A else gwAdGame0 D S A)
      (if branch then gwAdGame3 D S A else gwAdGame1 D S A) =
    2 * semiStaticAdvantage D (gwSSReduction D S branch A) := by
  let g : Bool → Game := fun ν ↦
    if ν then (if branch then gwAdGame3 D S A else gwAdGame1 D S A)
    else (if branch then gwAdGame2 D S A else gwAdGame0 D S A)
  have hmain : semiStaticGame D (gwSSReduction D S branch A) =
      (PMF.uniformOfFintype Bool).bind fun ν ↦ (g ν).map fun ν' ↦ (ν' == ν) := by
    -- Express `semiStaticGame` with `ν` at the very top.
    have hsemi : semiStaticGame D (gwSSReduction D S branch A) =
        (PMF.uniformOfFintype Bool).bind fun ν ↦
        (D.setup.bind fun pp ↦
        (A.init pp).bind fun st₀ ↦
        (PMF.uniformOfFintype (Fin L → Bool)).bind fun u ↦
        let Stilde := Finset.univ.image fun i : Fin L ↦ gwSlot L (i, !(u i))
        (sampleFin fun k : Fin (2 * L) ↦ D.genKey k pp).bind fun keysSS ↦
        (runAdaptiveQueriesEager (gwTransform D S) A (mkGWKeys keysSS u) A.queryBound st₀ ∅ ∅).bind
          fun res ↦
        match res with
        | none => PMF.uniformOfFintype Bool
        | some (st, gen, cor, Sstar) =>
          if Sstar ⊆ gen \ cor then
            (PMF.uniformOfFintype (Fin L → Bool)).bind fun w ↦
            let z : Fin L → Bool := fun i ↦ if i ∈ Sstar then xor (u i) (!branch) else w i
            let S_chal := gwSubset Sstar z branch
            let S_other := gwSubset Sstar z (!branch)
            (D.encaps S_other (fun k _ ↦ (keysSS k).2) pp).bind fun ⟨ch_other, ck_other⟩ ↦
            (D.encaps S_chal (fun k _ ↦ (keysSS k).2) pp).bind fun ⟨ch_chal, ck_real⟩ ↦
            (PMF.uniformOfFintype D.CK).bind fun ck ↦
            (PMF.uniformOfFintype D.CK).bind fun rk0 ↦
            (PMF.uniformOfFintype D.CK).bind fun d0 ↦
            (PMF.uniformOfFintype D.CK).bind fun rk_chal ↦
            (S.encrypt (if branch then rk0 else ck_other) (if branch then d0 else ck)).bind
              fun ct_other ↦
            (S.encrypt (if ν then rk_chal else ck_real) ck).bind fun ct_chal ↦
            let ch : DBEADHeader D.CH CT L :=
              if branch then ⟨ch_other, ch_chal, ct_other, ct_chal, z⟩
              else ⟨ch_chal, ch_other, ct_chal, ct_other, z⟩
            (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
            (PMF.uniformOfFintype Bool).bind fun μ ↦
            (A.guess st ch (if μ then ck₁ else ck)).map fun μ' ↦ (μ == μ')
          else PMF.uniformOfFintype Bool).map fun ν' ↦ (ν' == ν) := by
      -- First push `ν ← uniform Bool` inside `semiStaticGame` to the outside.
      rw [semiStaticGame_eq_bind]
      dsimp only [gwSSReduction]
      simp only [PMF.bind_map, Function.comp_def]
      -- Commute `u` inside `pp`, merge `keysSS_other` with `ownKeys` via `sampleFin_gwSplit`.
      rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool)) D.setup]
      have hbody : ∀ (pp : D.PP) (u : Fin L → Bool),
          let Stilde := Finset.univ.image fun i : Fin L ↦ gwSlot L (i, !(u i))
          ((sampleFin fun k : Fin (2 * L) ↦ D.genKey k pp).bind fun keysSS ↦
            ((A.init pp).bind fun st₀ ↦
              (sampleFin fun i : Fin L ↦ D.genKey (gwSlot L (i, u i)) pp).bind fun ownKeys ↦
              let keysAD : Fin L → DBEADUserSecretKey D.USK × DBEADUserPublicKey D.UPK := fun i ↦
                let otherUPK :=
                  (publicKeysOn Stilde keysSS (gwSlot L (i, !(u i)))).getD (ownKeys i).2
                let upk : DBEADUserPublicKey D.UPK :=
                  if u i then ⟨otherUPK, (ownKeys i).2⟩ else ⟨(ownKeys i).2, otherUPK⟩
                (⟨(ownKeys i).1, u i⟩, upk)
              (runAdaptiveQueriesEager (gwTransform D S) A keysAD A.queryBound st₀ ∅ ∅).bind
                fun res ↦
              match res with
              | none => PMF.pure (∅, none)
              | some (st, gen, cor, Sstar) =>
                if Sstar ⊆ gen \ cor then
                  (PMF.uniformOfFintype (Fin L → Bool)).bind fun w ↦
                  let z : Fin L → Bool := fun i ↦ if i ∈ Sstar then xor (u i) (!branch) else w i
                  let S_chal := gwSubset Sstar z branch
                  let S_other := gwSubset Sstar z (!branch)
                  let upksOther : (k : Fin (2 * L)) → k ∈ S_other → D.UPK :=
                    gwProjectUPKs Sstar z (!branch) (fun j _ ↦ (keysAD j).2)
                  (D.encaps S_other upksOther pp).bind fun ⟨ch_other, ck_other⟩ ↦
                  (PMF.uniformOfFintype D.CK).bind fun ck ↦
                  (PMF.uniformOfFintype D.CK).bind fun rk0 ↦
                  (PMF.uniformOfFintype D.CK).bind fun d0 ↦
                  (S.encrypt (if branch then rk0 else ck_other) (if branch then d0 else ck)).bind
                    fun ct_other ↦
                  (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
                  (PMF.uniformOfFintype Bool).map fun μ ↦
                    (S_chal, some (st, ch_other, ct_other, z, ck, ck₁, μ))
                else PMF.pure (∅, none)).bind fun ⟨Sstar, st₂⟩ ↦
            if Sstar ⊆ Stilde then
              (D.encaps Sstar (fun k _ ↦ (keysSS k).2) pp).bind fun ⟨ch, ck₀⟩ ↦
              (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
              (PMF.uniformOfFintype Bool).bind fun ν ↦
              (match st₂ with
                | none => PMF.uniformOfFintype Bool
                | some (st, ch_other, ct_other, z, ck, ck₁_ad, μ) =>
                  (S.encrypt (if ν then ck₁ else ck₀) ck).bind fun ct_chal ↦
                  let chAD : DBEADHeader D.CH CT L :=
                    if branch then ⟨ch_other, ch, ct_other, ct_chal, z⟩
                    else ⟨ch, ch_other, ct_chal, ct_other, z⟩
                  (A.guess st chAD (if μ then ck₁_ad else ck)).map fun μ' ↦ (μ == μ')).map
                fun ν' ↦ (ν == ν')
            else PMF.uniformOfFintype Bool) =
          (PMF.uniformOfFintype Bool).bind fun ν ↦
          ((A.init pp).bind fun st₀ ↦
            (sampleFin fun k : Fin (2 * L) ↦ D.genKey k pp).bind fun keysSS ↦
            (runAdaptiveQueriesEager (gwTransform D S) A (mkGWKeys keysSS u)
              A.queryBound st₀ ∅ ∅).bind fun res ↦
            match res with
            | none => PMF.uniformOfFintype Bool
            | some (st, gen, cor, Sstar) =>
              if Sstar ⊆ gen \ cor then
                (PMF.uniformOfFintype (Fin L → Bool)).bind fun w ↦
                let z : Fin L → Bool := fun i ↦ if i ∈ Sstar then xor (u i) (!branch) else w i
                let S_chal := gwSubset Sstar z branch
                let S_other := gwSubset Sstar z (!branch)
                (D.encaps S_other (fun k _ ↦ (keysSS k).2) pp).bind fun ⟨ch_other, ck_other⟩ ↦
                (D.encaps S_chal (fun k _ ↦ (keysSS k).2) pp).bind fun ⟨ch_chal, ck_real⟩ ↦
                (PMF.uniformOfFintype D.CK).bind fun ck ↦
                (PMF.uniformOfFintype D.CK).bind fun rk0 ↦
                (PMF.uniformOfFintype D.CK).bind fun d0 ↦
                (PMF.uniformOfFintype D.CK).bind fun rk_chal ↦
                (S.encrypt (if branch then rk0 else ck_other) (if branch then d0 else ck)).bind
                  fun ct_other ↦
                (S.encrypt (if ν then rk_chal else ck_real) ck).bind fun ct_chal ↦
                let ch : DBEADHeader D.CH CT L :=
                  if branch then ⟨ch_other, ch_chal, ct_other, ct_chal, z⟩
                  else ⟨ch_chal, ch_other, ct_chal, ct_other, z⟩
                (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
                (PMF.uniformOfFintype Bool).bind fun μ ↦
                (A.guess st ch (if μ then ck₁ else ck)).map fun μ' ↦ (μ == μ')
              else PMF.uniformOfFintype Bool).map fun ν' ↦ (ν' == ν) := by
        intro pp u Stilde
        -- Split `keysSS` on LHS via `sampleFin_gwSplit`; the `own` part of `keysSS` is unused!
        conv_lhs =>
          rw [sampleFin_gwSplit (fun k ↦ D.genKey k pp) u]
          simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
        have hmem_Stilde : ∀ i : Fin L, gwSlot L (i, !(u i)) ∈ Stilde := fun i ↦
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        have hsub_Schal : ∀ (Sstar : Finset (Fin L)) (w : Fin L → Bool),
            gwSubset Sstar (fun i ↦ if i ∈ Sstar then xor (u i) (!branch) else w i) branch ⊆
              Stilde := by
          intro Sstar w k hk
          rw [mem_gwSubset_iff] at hk
          obtain ⟨i, hi, rfl⟩ := hk
          have hbit : (if branch then !(if i ∈ Sstar then xor (u i) (!branch) else w i)
              else (if i ∈ Sstar then xor (u i) (!branch) else w i)) = !(u i) := by
            simp only [hi, ↓reduceIte]; cases branch <;> cases u i <;> rfl
          rw [hbit]
          exact hmem_Stilde i
        have hsplit_other : ∀ (own other : Fin L → D.USK × D.UPK) (i : Fin L),
            (match (gwSplitEquiv u).symm (gwSlot L (i, !(u i))) with
              | .inl j => own j | .inr j => other j) = other i := fun own other i ↦ by
          have hinv : (gwSplitEquiv u).symm (gwSlot L (i, !(u i))) = .inr i :=
            (gwSplitEquiv u).left_inv (.inr i)
          rw [hinv]
        have hsplit_own : ∀ (own other : Fin L → D.USK × D.UPK) (i : Fin L),
            (match (gwSplitEquiv u).symm (gwSlot L (i, u i)) with
              | .inl j => own j | .inr j => other j) = own i := fun own other i ↦ by
          have hinv : (gwSplitEquiv u).symm (gwSlot L (i, u i)) = .inl i :=
            (gwSplitEquiv u).left_inv (.inl i)
          rw [hinv]
        have hupk_Stilde : ∀ (own other : Fin L → D.USK × D.UPK) (k : Fin (2 * L)),
            k ∈ Stilde →
            (match (gwSplitEquiv u).symm k with
              | .inl j => own j | .inr j => other j).2 =
            (other ((gwSlot L).symm k).1).2 := by
          intro own other k hk
          rw [Finset.mem_image] at hk
          obtain ⟨i, -, rfl⟩ := hk
          rw [hsplit_other, Equiv.symm_apply_apply]
        -- Notice `own` from `sampleFin_gwSplit` is unused, so `PMF.bind_const` drops it,
        -- and `ownKeys` + `other` re-merge into `sampleFin (fun k ↦ D.genKey k pp)`!
        have hclean_outer : ∀ (own other : Fin L → D.USK × D.UPK),
            let keysComb : Fin (2 * L) → D.USK × D.UPK := fun k ↦
              match (gwSplitEquiv u).symm k with | .inl j => own j | .inr j => other j
            ((A.init pp).bind fun st₀ ↦
              (sampleFin fun i : Fin L ↦ D.genKey (gwSlot L (i, u i)) pp).bind fun ownKeys ↦
              let keysAD : Fin L → DBEADUserSecretKey D.USK × DBEADUserPublicKey D.UPK := fun i ↦
                let otherUPK :=
                  (publicKeysOn Stilde keysComb (gwSlot L (i, !(u i)))).getD (ownKeys i).2
                let upk : DBEADUserPublicKey D.UPK :=
                  if u i then ⟨otherUPK, (ownKeys i).2⟩ else ⟨(ownKeys i).2, otherUPK⟩
                (⟨(ownKeys i).1, u i⟩, upk)
              (runAdaptiveQueriesEager (gwTransform D S) A keysAD A.queryBound st₀ ∅ ∅).bind
                fun res ↦
              match res with
              | none =>
                (if (∅ : Finset (Fin (2 * L))) ⊆ Stilde then
                  (D.encaps ∅ (fun k _ ↦ (keysComb k).2) pp).bind fun ⟨_, _⟩ ↦
                  (PMF.uniformOfFintype D.CK).bind fun _ ↦
                  (PMF.uniformOfFintype Bool).bind fun ν ↦
                  (PMF.uniformOfFintype Bool).map fun ν' ↦ (ν == ν')
                else PMF.uniformOfFintype Bool)
              | some (st, gen, cor, Sstar) =>
                if Sstar ⊆ gen \ cor then
                  (PMF.uniformOfFintype (Fin L → Bool)).bind fun w ↦
                  let z : Fin L → Bool := fun i ↦ if i ∈ Sstar then xor (u i) (!branch) else w i
                  let S_chal := gwSubset Sstar z branch
                  let S_other := gwSubset Sstar z (!branch)
                  let upksOther : (k : Fin (2 * L)) → k ∈ S_other → D.UPK :=
                    gwProjectUPKs Sstar z (!branch) (fun j _ ↦ (keysAD j).2)
                  (D.encaps S_other upksOther pp).bind fun ⟨ch_other, ck_other⟩ ↦
                  (PMF.uniformOfFintype D.CK).bind fun ck ↦
                  (PMF.uniformOfFintype D.CK).bind fun rk0 ↦
                  (PMF.uniformOfFintype D.CK).bind fun d0 ↦
                  (S.encrypt (if branch then rk0 else ck_other) (if branch then d0 else ck)).bind
                    fun ct_other ↦
                  (PMF.uniformOfFintype D.CK).bind fun ck₁_ad ↦
                  (PMF.uniformOfFintype Bool).bind fun μ ↦
                  if S_chal ⊆ Stilde then
                    (D.encaps S_chal (fun k _ ↦ (keysComb k).2) pp).bind fun ⟨ch, ck₀⟩ ↦
                    (PMF.uniformOfFintype D.CK).bind fun rk_chal ↦
                    (PMF.uniformOfFintype Bool).bind fun ν ↦
                    ((S.encrypt (if ν then rk_chal else ck₀) ck).bind fun ct_chal ↦
                      let chAD : DBEADHeader D.CH CT L :=
                        if branch then ⟨ch_other, ch, ct_other, ct_chal, z⟩
                        else ⟨ch, ch_other, ct_chal, ct_other, z⟩
                      (A.guess st chAD (if μ then ck₁_ad else ck)).map fun μ' ↦ (μ == μ')).map
                      fun ν' ↦ (ν == ν')
                  else PMF.uniformOfFintype Bool
                else
                  if (∅ : Finset (Fin (2 * L))) ⊆ Stilde then
                    (D.encaps ∅ (fun k _ ↦ (keysComb k).2) pp).bind fun ⟨_, _⟩ ↦
                    (PMF.uniformOfFintype D.CK).bind fun _ ↦
                    (PMF.uniformOfFintype Bool).bind fun ν ↦
                    (PMF.uniformOfFintype Bool).map fun ν' ↦ (ν == ν')
                  else PMF.uniformOfFintype Bool) =
            (A.init pp).bind fun st₀ ↦
            (sampleFin fun i : Fin L ↦ D.genKey (gwSlot L (i, u i)) pp).bind fun ownKeys ↦
            let keysComb' : Fin (2 * L) → D.USK × D.UPK := fun k ↦
              match (gwSplitEquiv u).symm k with | .inl j => ownKeys j | .inr j => other j
            (runAdaptiveQueriesEager (gwTransform D S) A (mkGWKeys keysComb' u)
              A.queryBound st₀ ∅ ∅).bind fun res ↦
            match res with
            | none => PMF.uniformOfFintype Bool
            | some (st, gen, cor, Sstar) =>
              if Sstar ⊆ gen \ cor then
                (PMF.uniformOfFintype (Fin L → Bool)).bind fun w ↦
                let z : Fin L → Bool := fun i ↦ if i ∈ Sstar then xor (u i) (!branch) else w i
                let S_chal := gwSubset Sstar z branch
                let S_other := gwSubset Sstar z (!branch)
                (D.encaps S_other (fun k _ ↦ (keysComb' k).2) pp).bind fun ⟨ch_other, ck_other⟩ ↦
                (D.encaps S_chal (fun k _ ↦ (keysComb' k).2) pp).bind fun ⟨ch_chal, ck_real⟩ ↦
                (PMF.uniformOfFintype D.CK).bind fun ck ↦
                (PMF.uniformOfFintype D.CK).bind fun rk0 ↦
                (PMF.uniformOfFintype D.CK).bind fun d0 ↦
                (PMF.uniformOfFintype D.CK).bind fun rk_chal ↦
                (S.encrypt (if branch then rk0 else ck_other) (if branch then d0 else ck)).bind
                  fun ct_other ↦
                (PMF.uniformOfFintype Bool).bind fun ν ↦
                ((S.encrypt (if ν then rk_chal else ck_real) ck).bind fun ct_chal ↦
                  let chAD : DBEADHeader D.CH CT L :=
                    if branch then ⟨ch_other, ch_chal, ct_other, ct_chal, z⟩
                    else ⟨ch_chal, ch_other, ct_chal, ct_other, z⟩
                  (PMF.uniformOfFintype D.CK).bind fun ck₁_ad ↦
                  (PMF.uniformOfFintype Bool).bind fun μ ↦
                  (A.guess st chAD (if μ then ck₁_ad else ck)).map fun μ' ↦ (μ == μ')).map
                  fun ν' ↦ (ν' == ν)
              else PMF.uniformOfFintype Bool := by
          intro own other
          congr 1; funext st₀
          congr 1; funext ownKeys
          have hkeysAD :
              (fun i : Fin L ↦
                let otherUPK := (publicKeysOn Stilde (fun k ↦ match (gwSplitEquiv u).symm k with
                  | .inl j => own j | .inr j => other j) (gwSlot L (i, !(u i)))).getD (ownKeys i).2
                let upk : DBEADUserPublicKey D.UPK :=
                  if u i then ⟨otherUPK, (ownKeys i).2⟩ else ⟨(ownKeys i).2, otherUPK⟩
                ((⟨(ownKeys i).1, u i⟩, upk) :
                  DBEADUserSecretKey D.USK × DBEADUserPublicKey D.UPK)) =
              mkGWKeys (fun k ↦ match (gwSplitEquiv u).symm k with
                | .inl j => ownKeys j | .inr j => other j) u := by
            funext i
            rw [mkGWKeys_apply, publicKeysOn_apply]
            dsimp only
            rw [ite_eq_left (hmem_Stilde i), Option.getD_some, hsplit_other]
            cases hui : u i
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have h0 := hsplit_own ownKeys other i
              have h1 := hsplit_other ownKeys other i
              simp only [hui, Bool.not_false] at h0 h1
              rw [h0, h1]
            · simp only [↓reduceIte]
              have h0 := hsplit_own ownKeys other i
              have h1 := hsplit_other ownKeys other i
              simp only [hui, Bool.not_true] at h0 h1
              rw [h0, h1]
          rw [hkeysAD]
          dsimp only
          congr 1; funext res
          have hnone_eq :
              (if (∅ : Finset (Fin (2 * L))) ⊆ Stilde then
                (D.encaps ∅ (fun k _ ↦ (match (gwSplitEquiv u).symm k with
                  | .inl j => own j | .inr j => other j).2) pp).bind fun ⟨_, _⟩ ↦
                (PMF.uniformOfFintype D.CK).bind fun _ ↦
                (PMF.uniformOfFintype Bool).bind fun ν ↦
                (PMF.uniformOfFintype Bool).map fun ν' ↦ (ν == ν')
              else PMF.uniformOfFintype Bool) = PMF.uniformOfFintype Bool := by
            rw [ite_eq_left (Finset.empty_subset _)]
            have hbeq : ((PMF.uniformOfFintype Bool).bind fun ν ↦
                (PMF.uniformOfFintype Bool).map fun ν' ↦ (ν == ν')) =
                PMF.uniformOfFintype Bool := by
              have hcomm_beq : ∀ ν : Bool,
                  ((PMF.uniformOfFintype Bool).map fun ν' ↦ (ν == ν')) =
                  ((PMF.uniformOfFintype Bool).map fun ν' ↦ (ν' == ν)) := fun ν ↦ by
                congr 1; funext ν'; exact Bool.beq_comm
              simp_rw [hcomm_beq]
              exact Game.uniform_bool_bind_map_beq_const _
            simp_rw [hbeq, PMF.bind_const]
          rcases res with _ | ⟨st, gen, cor, Sstar⟩
          · exact hnone_eq
          · by_cases hsub : Sstar ⊆ gen \ cor
            · simp only [hsub, ↓reduceIte]
              congr 1; funext w
              have hS_sub :
                  gwSubset Sstar (fun i ↦ if i ∈ Sstar then xor (u i) (!branch) else w i) branch ⊆
                    Stilde := hsub_Schal Sstar w
              have hupk_other : gwProjectUPKs Sstar
                    (fun i ↦ if i ∈ Sstar then xor (u i) (!branch) else w i) (!branch)
                  (fun j _ ↦ (mkGWKeys (fun k ↦ match (gwSplitEquiv u).symm k with
                    | .inl j => ownKeys j | .inr j => other j) u j).2) =
                  fun k _ ↦ (match (gwSplitEquiv u).symm k with
                    | .inl j => ownKeys j | .inr j => other j).2 := by
                funext k hk
                rw [gwProjectUPKs_apply_total, mkGWKeys_snd]
                set p := (gwSlot L).symm k with hp
                have hkp : gwSlot L p = k := (gwSlot L).apply_symm_apply k
                cases hb : p.2
                · rw [DBEADUserPublicKey.getSlot_false]; simp [← hb, hkp]
                · rw [DBEADUserPublicKey.getSlot_true]; simp [← hb, hkp]
              have hupk_chal : (fun (k : Fin (2 * L))
                    (hk : k ∈ gwSubset Sstar
                      (fun i ↦ if i ∈ Sstar then xor (u i) (!branch) else w i) branch) ↦
                  (match (gwSplitEquiv u).symm k with
                    | .inl j => own j | .inr j => other j).2) =
                  fun k _ ↦ (match (gwSplitEquiv u).symm k with
                    | .inl j => ownKeys j | .inr j => other j).2 := by
                funext k hk
                rw [hupk_Stilde own other k (hS_sub hk), hupk_Stilde ownKeys other k (hS_sub hk)]
              rw [hupk_other]
              congr 1; funext ⟨ch_other, ck_other⟩
              simp only [hS_sub, ↓reduceIte, hupk_chal]
              -- Commute `D.encaps S_chal` outside `ck, rk0, d0, ct_other, ck₁_ad, μ`.
              have hswap_enc : ∀ {γ : Type} (μp : PMF γ)
                  (F : γ → D.CH × D.CK → Game),
                  (μp.bind fun x ↦
                    (D.encaps
                      (gwSubset Sstar
                        (fun i ↦ if i ∈ Sstar then xor (u i) (!branch) else w i) branch)
                      (fun k _ ↦ (match (gwSplitEquiv u).symm k with
                        | .inl j => ownKeys j | .inr j => other j).2) pp).bind
                      fun p ↦ F x p) =
                  (D.encaps
                    (gwSubset Sstar
                      (fun i ↦ if i ∈ Sstar then xor (u i) (!branch) else w i) branch)
                    (fun k _ ↦ (match (gwSplitEquiv u).symm k with
                      | .inl j => ownKeys j | .inr j => other j).2) pp).bind
                    fun p ↦ μp.bind fun x ↦ F x p :=
                fun μp F ↦ PMF.bind_comm μp _ F
              simp_rw [hswap_enc (PMF.uniformOfFintype Bool),
                hswap_enc (PMF.uniformOfFintype D.CK),
                hswap_enc (S.encrypt _ _),
                hswap_enc (PMF.uniformOfFintype D.CK)]
              congr 1; funext ⟨ch_chal, ck_real⟩
              congr 1; funext ck
              congr 1; funext rk0
              congr 1; funext d0
              conv_lhs =>
                arg 2; ext ct_other; arg 2; ext ck₁_ad
                rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
              conv_lhs =>
                arg 2; ext ct_other
                rw [PMF.bind_comm (PMF.uniformOfFintype D.CK)]
              rw [PMF.bind_comm (S.encrypt _ _)]
              congr 1; funext rk_chal
              congr 1; funext ct_other
              conv_lhs =>
                arg 2; ext ck₁_ad
                rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
              rw [PMF.bind_comm (PMF.uniformOfFintype D.CK)]
              congr 1; funext ν
              simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
              conv_lhs =>
                arg 2; ext ck₁_ad
                rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (S.encrypt _ ck)]
              rw [PMF.bind_comm (PMF.uniformOfFintype D.CK) (S.encrypt _ ck)]
              congr 1; funext ct_chal
              congr 1; funext ck₁_ad
              congr 1; funext μ
              congr 1; funext μ'
              exact Bool.beq_comm
            · simp only [hsub, ↓reduceIte]; exact hnone_eq
        -- Apply `hclean_outer`, drop unused outer `own`, merge `ownKeys`+`other`, pull `ν` out!
        trans ((sampleFin fun i : Fin L ↦ D.genKey (gwSlot L (i, !(u i))) pp).bind fun other ↦
          (A.init pp).bind fun st₀ ↦
          (sampleFin fun i : Fin L ↦ D.genKey (gwSlot L (i, u i)) pp).bind fun ownKeys ↦
          let keysComb' : Fin (2 * L) → D.USK × D.UPK := fun k ↦
            match (gwSplitEquiv u).symm k with | .inl j => ownKeys j | .inr j => other j
          (runAdaptiveQueriesEager (gwTransform D S) A (mkGWKeys keysComb' u)
            A.queryBound st₀ ∅ ∅).bind fun res ↦
          match res with
          | none => PMF.uniformOfFintype Bool
          | some (st, gen, cor, Sstar) =>
            if Sstar ⊆ gen \ cor then
              (PMF.uniformOfFintype (Fin L → Bool)).bind fun w ↦
              let z : Fin L → Bool := fun i ↦ if i ∈ Sstar then xor (u i) (!branch) else w i
              let S_chal := gwSubset Sstar z branch
              let S_other := gwSubset Sstar z (!branch)
              (D.encaps S_other (fun k _ ↦ (keysComb' k).2) pp).bind fun ⟨ch_other, ck_other⟩ ↦
              (D.encaps S_chal (fun k _ ↦ (keysComb' k).2) pp).bind fun ⟨ch_chal, ck_real⟩ ↦
              (PMF.uniformOfFintype D.CK).bind fun ck ↦
              (PMF.uniformOfFintype D.CK).bind fun rk0 ↦
              (PMF.uniformOfFintype D.CK).bind fun d0 ↦
              (PMF.uniformOfFintype D.CK).bind fun rk_chal ↦
              (S.encrypt (if branch then rk0 else ck_other) (if branch then d0 else ck)).bind
                fun ct_other ↦
              (PMF.uniformOfFintype Bool).bind fun ν ↦
              ((S.encrypt (if ν then rk_chal else ck_real) ck).bind fun ct_chal ↦
                let chAD : DBEADHeader D.CH CT L :=
                  if branch then ⟨ch_other, ch_chal, ct_other, ct_chal, z⟩
                  else ⟨ch_chal, ch_other, ct_chal, ct_other, z⟩
                (PMF.uniformOfFintype D.CK).bind fun ck₁_ad ↦
                (PMF.uniformOfFintype Bool).bind fun μ ↦
                (A.guess st chAD (if μ then ck₁_ad else ck)).map fun μ' ↦ (μ == μ')).map
                fun ν' ↦ (ν' == ν)
            else PMF.uniformOfFintype Bool)
        · refine Eq.trans ?_ (PMF.bind_const
            (sampleFin fun i : Fin L ↦ D.genKey (gwSlot L (i, u i)) pp) _)
          congr 1; funext own; congr 1; funext other
          rw [← hclean_outer own other]
          congr 1; funext st₀; congr 1; funext ownKeys; congr 1; funext res
          rcases res with _ | ⟨st, gen, cor, Sstar⟩
          · simp only [PMF.pure_bind]; rfl
          · by_cases hsub : Sstar ⊆ gen \ cor
            · simp only [hsub, ↓reduceIte, PMF.bind_bind, PMF.bind_map, Function.comp_def]; rfl
            · simp only [hsub, ↓reduceIte, PMF.pure_bind]; rfl
        -- Merge `other` and `ownKeys` back via `sampleFin_gwSplit`, and pull `ν` to the outside.
        rw [PMF.bind_comm (sampleFin fun i : Fin L ↦ D.genKey (gwSlot L (i, !(u i))) pp)
          (A.init pp)]
        conv_rhs =>
          simp only [PMF.map_bind]
        have hpull_ν : ∀ (st₀ : A.State) (keysSS : Fin (2 * L) → D.USK × D.UPK),
            ((runAdaptiveQueriesEager (gwTransform D S) A (mkGWKeys keysSS u)
              A.queryBound st₀ ∅ ∅).bind fun res ↦
              match res with
              | none => PMF.uniformOfFintype Bool
              | some (st, gen, cor, Sstar) =>
                if Sstar ⊆ gen \ cor then
                  (PMF.uniformOfFintype (Fin L → Bool)).bind fun w ↦
                  let z : Fin L → Bool := fun i ↦ if i ∈ Sstar then xor (u i) (!branch) else w i
                  let S_chal := gwSubset Sstar z branch
                  let S_other := gwSubset Sstar z (!branch)
                  (D.encaps S_other (fun k _ ↦ (keysSS k).2) pp).bind fun ⟨ch_other, ck_other⟩ ↦
                  (D.encaps S_chal (fun k _ ↦ (keysSS k).2) pp).bind fun ⟨ch_chal, ck_real⟩ ↦
                  (PMF.uniformOfFintype D.CK).bind fun ck ↦
                  (PMF.uniformOfFintype D.CK).bind fun rk0 ↦
                  (PMF.uniformOfFintype D.CK).bind fun d0 ↦
                  (PMF.uniformOfFintype D.CK).bind fun rk_chal ↦
                  (S.encrypt (if branch then rk0 else ck_other) (if branch then d0 else ck)).bind
                    fun ct_other ↦
                  (PMF.uniformOfFintype Bool).bind fun ν ↦
                  ((S.encrypt (if ν then rk_chal else ck_real) ck).bind fun ct_chal ↦
                    let chAD : DBEADHeader D.CH CT L :=
                      if branch then ⟨ch_other, ch_chal, ct_other, ct_chal, z⟩
                      else ⟨ch_chal, ch_other, ct_chal, ct_other, z⟩
                    (PMF.uniformOfFintype D.CK).bind fun ck₁_ad ↦
                    (PMF.uniformOfFintype Bool).bind fun μ ↦
                    (A.guess st chAD (if μ then ck₁_ad else ck)).map fun μ' ↦ (μ == μ')).map
                    fun ν' ↦ (ν' == ν)
                else PMF.uniformOfFintype Bool) =
            (PMF.uniformOfFintype Bool).bind fun ν ↦
              (runAdaptiveQueriesEager (gwTransform D S) A (mkGWKeys keysSS u)
                A.queryBound st₀ ∅ ∅).bind fun res ↦
              (match res with
              | none => PMF.uniformOfFintype Bool
              | some (st, gen, cor, Sstar) =>
                if Sstar ⊆ gen \ cor then
                  (PMF.uniformOfFintype (Fin L → Bool)).bind fun w ↦
                  let z : Fin L → Bool := fun i ↦ if i ∈ Sstar then xor (u i) (!branch) else w i
                  let S_chal := gwSubset Sstar z branch
                  let S_other := gwSubset Sstar z (!branch)
                  (D.encaps S_other (fun k _ ↦ (keysSS k).2) pp).bind fun ⟨ch_other, ck_other⟩ ↦
                  (D.encaps S_chal (fun k _ ↦ (keysSS k).2) pp).bind fun ⟨ch_chal, ck_real⟩ ↦
                  (PMF.uniformOfFintype D.CK).bind fun ck ↦
                  (PMF.uniformOfFintype D.CK).bind fun rk0 ↦
                  (PMF.uniformOfFintype D.CK).bind fun d0 ↦
                  (PMF.uniformOfFintype D.CK).bind fun rk_chal ↦
                  (S.encrypt (if branch then rk0 else ck_other) (if branch then d0 else ck)).bind
                    fun ct_other ↦
                  (S.encrypt (if ν then rk_chal else ck_real) ck).bind fun ct_chal ↦
                  let ch : DBEADHeader D.CH CT L :=
                    if branch then ⟨ch_other, ch_chal, ct_other, ct_chal, z⟩
                    else ⟨ch_chal, ch_other, ct_chal, ct_other, z⟩
                  (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
                  (PMF.uniformOfFintype Bool).bind fun μ ↦
                  (A.guess st ch (if μ then ck₁ else ck)).map fun μ' ↦ (μ == μ')
                else PMF.uniformOfFintype Bool).map fun ν' ↦ (ν' == ν) := by
          intro st₀ keysSS
          rw [PMF.bind_comm (PMF.uniformOfFintype Bool)
            (runAdaptiveQueriesEager (gwTransform D S) A (mkGWKeys keysSS u) A.queryBound st₀ ∅ ∅)]
          congr 1; funext res
          rcases res with _ | ⟨st, gen, cor, Sstar⟩
          · exact (Game.uniform_bool_bind_map_beq_const _).symm
          · by_cases hsub : Sstar ⊆ gen \ cor
            · simp only [hsub, ↓reduceIte]
              have hsw : ∀ {γ : Type} (μp : PMF γ) (F : γ → Bool → Game),
                  ((PMF.uniformOfFintype Bool).bind fun ν ↦ μp.bind fun x ↦ F x ν) =
                  μp.bind fun x ↦ (PMF.uniformOfFintype Bool).bind fun ν ↦ F x ν :=
                fun μp F ↦ PMF.bind_comm (PMF.uniformOfFintype Bool) μp (fun ν x ↦ F x ν)
              simp only [PMF.map_bind]
              rw [hsw]; congr 1; funext w
              rw [hsw]; congr 1; funext ⟨ch_other, ck_other⟩
              rw [hsw]; congr 1; funext ⟨ch_chal, ck_real⟩
              rw [hsw]; congr 1; funext ck
              rw [hsw]; congr 1; funext rk0
              rw [hsw]; congr 1; funext d0
              rw [hsw]; congr 1; funext rk_chal
              rw [hsw]
            · simp only [hsub, ↓reduceIte]
              exact (Game.uniform_bool_bind_map_beq_const _).symm
        conv_lhs =>
          arg 2; ext st₀
          rw [PMF.bind_comm (sampleFin fun i : Fin L ↦ D.genKey (gwSlot L (i, !(u i))) pp)
            (sampleFin fun i : Fin L ↦ D.genKey (gwSlot L (i, u i)) pp)]
        conv_rhs =>
          rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (A.init pp)]
          arg 2; ext st₀
          rw [PMF.bind_comm (PMF.uniformOfFintype Bool)
            (sampleFin fun k : Fin (2 * L) ↦ D.genKey k pp)]
          arg 2; ext keysSS
          rw [← hpull_ν st₀ keysSS]
        congr 1; funext st₀
        conv_rhs =>
          rw [sampleFin_gwSplit (fun k ↦ D.genKey k pp) u]
          simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
        rfl
      simp_rw [hbody]
      conv_lhs =>
        arg 2; ext pp
        rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool)) (PMF.uniformOfFintype Bool)]
      rw [PMF.bind_comm D.setup (PMF.uniformOfFintype Bool)]
      congr 1; funext ν
      simp only [PMF.map_bind]
      congr 1; funext pp
      rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool)) (A.init pp)]
    rw [hsemi]
    congr 1; funext ν
    congr 1
    -- Match the inner game for each `(branch, ν)` with `g ν` using `gw_u_z_reparam`!
    have hg : g ν = gwHybridCore D S A
        (if branch then 2 else if ν then 1 else 0)
        (if branch then (if ν then 1 else 0) else 0) := by
      dsimp only [g]
      rw [gwAdGame0_eq_core, gwAdGame1_eq_core, gwAdGame2_eq_core, gwAdGame3_eq_core]
      cases branch <;> cases ν <;> rfl
    rw [hg, gwHybridCore_eq_bind]
    congr 1; funext pp
    congr 1; funext st₀
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin L → Bool))
      (sampleFin fun k : Fin (2 * L) ↦ D.genKey k pp)]
    congr 1; funext keysSS
    refine (gw_u_z_reparam D S A st₀ keysSS branch (fun st Sstar z ↦
      (D.encaps (gwSubset Sstar z (!branch)) (fun k _ ↦ (keysSS k).2) pp).bind
        fun ⟨ch_other, ck_other⟩ ↦
      (D.encaps (gwSubset Sstar z branch) (fun k _ ↦ (keysSS k).2) pp).bind
        fun ⟨ch_chal, ck_real⟩ ↦
      (PMF.uniformOfFintype D.CK).bind fun ck ↦
      (PMF.uniformOfFintype D.CK).bind fun rk0 ↦
      (PMF.uniformOfFintype D.CK).bind fun d0 ↦
      (PMF.uniformOfFintype D.CK).bind fun rk_chal ↦
      (S.encrypt (if branch then rk0 else ck_other) (if branch then d0 else ck)).bind
        fun ct_other ↦
      (S.encrypt (if ν then rk_chal else ck_real) ck).bind fun ct_chal ↦
      let ch : DBEADHeader D.CH CT L :=
        if branch then ⟨ch_other, ch_chal, ct_other, ct_chal, z⟩
        else ⟨ch_chal, ch_other, ct_chal, ct_other, z⟩
      (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
      (PMF.uniformOfFintype Bool).bind fun μ ↦
      (A.guess st ch (if μ then ck₁ else ck)).map fun μ' ↦ (μ == μ'))).symm.trans ?_
    congr 1; funext u
    congr 1; funext res
    rcases res with _ | ⟨st, gen, cor, Sstar⟩
    · rfl
    · by_cases hsub : Sstar ⊆ gen \ cor
      · simp only [hsub, ↓reduceIte]
        congr 1; funext z
        cases branch <;> cases ν
        · -- `branch = false, ν = false` (`gwAdGame0`)
          simp only [Bool.false_eq_true, ↓reduceIte, Fin.reduceEq]
          rw [PMF.bind_comm (D.encaps (gwSubset Sstar z (!false)) _ pp)
            (D.encaps (gwSubset Sstar z false) _ pp)]
          congr 1; funext ⟨ch0, ck0⟩
          congr 1; funext ⟨ch1, ck1⟩
          congr 1; funext ck
          simp only [PMF.bind_const]
          rw [PMF.bind_comm (S.encrypt ck1 ck) (S.encrypt ck0 ck)]
        · -- `branch = false, ν = true` (`gwAdGame1`)
          simp only [Bool.false_eq_true, ↓reduceIte, Fin.reduceEq]
          rw [PMF.bind_comm (D.encaps (gwSubset Sstar z (!false)) _ pp)
            (D.encaps (gwSubset Sstar z false) _ pp)]
          congr 1; funext ⟨ch0, ck0⟩
          congr 1; funext ⟨ch1, ck1⟩
          congr 1; funext ck
          simp only [PMF.bind_const]
          congr 1; funext rk0
          rw [PMF.bind_comm (S.encrypt ck1 ck) (S.encrypt rk0 ck)]
        · -- `branch = true, ν = false` (`gwAdGame2`)
          simp only [Bool.false_eq_true, ↓reduceIte, Fin.reduceEq]
          congr 1; funext ⟨ch0, ck0⟩
          congr 1; funext ⟨ch1, ck1⟩
          congr 1; funext ck
          congr 1; funext rk0
          simp only [PMF.bind_const]
        · -- `branch = true, ν = true` (`gwAdGame3`)
          simp only [↓reduceIte, Fin.reduceEq]
          congr 1; funext ⟨ch0, ck0⟩
          congr 1; funext ⟨ch1, ck1⟩
          congr 1; funext ck
          congr 1; funext rk0
          rw [PMF.bind_comm (PMF.uniformOfFintype D.CK) (PMF.uniformOfFintype D.CK)]
          congr 1; funext rk1
          congr 1; funext d0
          simp only [PMF.bind_const]
      · simp only [hsub, ↓reduceIte]
  rw [semiStaticAdvantage_eq_guessingAdvantage, hmain]
  exact Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq g


/-- **Lemma `lem:conv-ss-to-ad` (Concrete Gentry–Waters Security Bound)** (`main.tex:536-539`):
the adaptive advantage of any adversary `A` against `gwTransform D S` is bounded by
`2 Adv^{SS}(B_0) + 2 Adv^{OMI}(B_{SKE,0}) + 2 Adv^{SS}(B_1) + 2 Adv^{OMI}(B_{SKE,1})`. -/
theorem gwTransform_adaptiveAdvantage_le {L : ℕ} {CT : Type} (D : DBEScheme (2 * L))
    (S : SKEScheme D.CK D.CK CT) (A : AdaptiveAdversary (gwTransform D S))
    (hS_key : S.genKey = PMF.uniformOfFintype D.CK)
    (hS_valid : ∀ m₀ m₁ : D.CK, S.validChallenge m₀ m₁ = true) :
    adaptiveAdvantage (gwTransform D S) A ≤
      2 * semiStaticAdvantage D (gwSSReduction D S false A) +
      2 * omiAdvantage S (gwSKEReduction D S false A) +
      2 * semiStaticAdvantage D (gwSSReduction D S true A) +
      2 * omiAdvantage S (gwSKEReduction D S true A) := by
  have h0 := gwAdGame0_eq_adaptiveGame D S A
  have h4 := gwAdGame4_eq_uniform D S A
  have h01 : Game.advantage (gwAdGame0 D S A) (gwAdGame1 D S A) =
      2 * semiStaticAdvantage D (gwSSReduction D S false A) :=
    advantage_gwSSReduction D S false A
  have h12 : Game.advantage (gwAdGame1 D S A) (gwAdGame2 D S A) =
      2 * omiAdvantage S (gwSKEReduction D S false A) :=
    advantage_gwSKEReduction D S false A hS_key hS_valid
  have h23 : Game.advantage (gwAdGame2 D S A) (gwAdGame3 D S A) =
      2 * semiStaticAdvantage D (gwSSReduction D S true A) :=
    advantage_gwSSReduction D S true A
  have h34 : Game.advantage (gwAdGame3 D S A) (gwAdGame4 D S A) =
      2 * omiAdvantage S (gwSKEReduction D S true A) :=
    advantage_gwSKEReduction D S true A hS_key hS_valid
  rw [adaptiveAdvantage_eq_guessingAdvantage, Game.guessingAdvantage, ← h0, ← h4]
  have t1 := Game.advantage_triangle (gwAdGame0 D S A) (gwAdGame1 D S A) (gwAdGame4 D S A)
  have t2 := Game.advantage_triangle (gwAdGame1 D S A) (gwAdGame2 D S A) (gwAdGame4 D S A)
  have t3 := Game.advantage_triangle (gwAdGame2 D S A) (gwAdGame3 D S A) (gwAdGame4 D S A)
  calc
    Game.advantage (gwAdGame0 D S A) (gwAdGame4 D S A)
      ≤ Game.advantage (gwAdGame0 D S A) (gwAdGame1 D S A) +
        Game.advantage (gwAdGame1 D S A) (gwAdGame4 D S A) := t1
    _ ≤ Game.advantage (gwAdGame0 D S A) (gwAdGame1 D S A) +
        (Game.advantage (gwAdGame1 D S A) (gwAdGame2 D S A) +
          Game.advantage (gwAdGame2 D S A) (gwAdGame4 D S A)) := add_le_add le_rfl t2
    _ ≤ Game.advantage (gwAdGame0 D S A) (gwAdGame1 D S A) +
        (Game.advantage (gwAdGame1 D S A) (gwAdGame2 D S A) +
          (Game.advantage (gwAdGame2 D S A) (gwAdGame3 D S A) +
            Game.advantage (gwAdGame3 D S A) (gwAdGame4 D S A))) :=
        add_le_add le_rfl (add_le_add le_rfl t3)
    _ = _ := by rw [h01, h12, h23, h34]; ring

/-- **Lemma `lem:conv-ss-to-ad` (Asymptotic Gentry–Waters Conversion)** (`main.tex:536-539`):
if `D` is semi-statically secure and `S` is OMI-secure (with uniform key generation and equal-length
key admissibility), then `gwTransform D S` is adaptively secure. -/
theorem gwTransform_adaptivelySecure {L : ℕ → ℕ} {CT : ℕ → Type}
    (D : ∀ n, DBEScheme (2 * L n)) (S : ∀ n, SKEScheme (D n).CK (D n).CK (CT n))
    (hS_key : ∀ n, (S n).genKey = PMF.uniformOfFintype (D n).CK)
    (hS_valid : ∀ n (m₀ m₁ : (D n).CK), (S n).validChallenge m₀ m₁ = true)
    (AdmissibleSS : (∀ n, SemiStaticAdversary (D n)) → Prop)
    (AdmissibleSKE : (∀ n, OMIAdversary (S n)) → Prop)
    (AdmissibleAD : (∀ n, AdaptiveAdversary (gwTransform (D n) (S n))) → Prop)
    (hSS : SemiStaticallySecure (fun n ↦ 2 * L n) D AdmissibleSS)
    (hSKE : OMISecure S AdmissibleSKE)
    (hRedSS : ∀ b A, AdmissibleAD A →
      AdmissibleSS (fun n ↦ gwSSReduction (D n) (S n) b (A n)))
    (hRedSKE : ∀ b A, AdmissibleAD A →
      AdmissibleSKE (fun n ↦ gwSKEReduction (D n) (S n) b (A n))) :
    AdaptivelySecure L (fun n ↦ gwTransform (D n) (S n)) AdmissibleAD := by
  intro A hA
  have hSS0 : Negligible (fun n ↦ semiStaticAdvantage (D n)
      (gwSSReduction (D n) (S n) false (A n))) := hSS _ (hRedSS false A hA)
  have hSS1 : Negligible (fun n ↦ semiStaticAdvantage (D n)
      (gwSSReduction (D n) (S n) true (A n))) := hSS _ (hRedSS true A hA)
  have hSKE0 : Negligible (fun n ↦ omiAdvantage (S n)
      (gwSKEReduction (D n) (S n) false (A n))) := hSKE _ (hRedSKE false A hA)
  have hSKE1 : Negligible (fun n ↦ omiAdvantage (S n)
      (gwSKEReduction (D n) (S n) true (A n))) := hSKE _ (hRedSKE true A hA)
  have h2 : ∀ {ε : ℕ → ℝ≥0}, Negligible ε → Negligible (fun n ↦ 2 * ε n) := fun hε ↦ by
    have hpoly2 : PolynomiallyBounded (fun _ : ℕ ↦ 2) :=
      polynomiallyBounded_iff_le.mpr ⟨2, 0, fun _ ↦ by simp⟩
    have h := hε.polynomiallyBounded_mul hpoly2
    exact h.congr fun n ↦ by simp
  have hsum := (((h2 hSS0).add (h2 hSKE0)).add (h2 hSS1)).add (h2 hSKE1)
  exact negligible_of_le hsum fun n ↦
    gwTransform_adaptiveAdvantage_le (D n) (S n) (A n) (hS_key n) (hS_valid n)

/-- Transport an SKE scheme across a key/message type equality `α = β`. -/
@[expose] noncomputable def SKEScheme.castKeyMsg {α β CT : Type} (h : α = β)
    (S : SKEScheme β β CT) : SKEScheme α α CT :=
  h ▸ S

private theorem SKEScheme.castKeyMsg_genKey {α β CT : Type} [inst1 : Fintype α] [Nonempty α]
    [inst2 : Fintype β] [Nonempty β] (h : α = β) (S : SKEScheme β β CT)
    (hgen : S.genKey = PMF.uniformOfFintype β) :
    (S.castKeyMsg h).genKey = PMF.uniformOfFintype α := by
  subst h
  have hF : inst1 = inst2 := Subsingleton.elim _ _
  subst hF
  exact hgen

private theorem SKEScheme.castKeyMsg_validChallenge {α β CT : Type} (h : α = β)
    (S : SKEScheme β β CT) (hval : ∀ m₀ m₁ : β, S.validChallenge m₀ m₁ = true) :
    ∀ m₀ m₁ : α, (S.castKeyMsg h).validChallenge m₀ m₁ = true := by
  subst h; exact hval

private theorem SKEScheme.castKeyMsg_omiAdvantage_eq_zero {α β CT : Type} (h : α = β)
    (S : SKEScheme β β CT) (hzero : ∀ B : OMIAdversary S, omiAdvantage S B = 0)
    (B : OMIAdversary (S.castKeyMsg h)) :
    omiAdvantage (S.castKeyMsg h) B = 0 := by
  subst h; exact hzero B

/-- **Lemma `lem:conv-ss-to-ad` (Existential Form)** (`main.tex:536-539`): given any semi-statically
secure `2L`-user DBE scheme family with `BitString (k n)` session keys, there exists an adaptively
secure `L`-user DBE scheme family (instantiated unconditionally via `gwTransform D (otpSKE k)`). -/
theorem exists_adaptivelySecure_of_semiStaticallySecure {L k : ℕ → ℕ}
    (D : ∀ n, DBEScheme (2 * L n)) (hCK : ∀ n, (D n).CK = BitString (k n))
    (AdmissibleSS : (∀ n, SemiStaticAdversary (D n)) → Prop)
    (hSS : SemiStaticallySecure (fun n ↦ 2 * L n) D AdmissibleSS) :
    ∃ (D_AD : ∀ n, DBEScheme (L n))
      (AdmissibleAD : (∀ n, AdaptiveAdversary (D_AD n)) → Prop),
      (∃ (hD : D_AD = fun n ↦ gwTransform (D n) ((otpSKE (k n)).castKeyMsg (hCK n))),
        ∀ A, (∀ b, AdmissibleSS (fun n ↦
          gwSSReduction (D n) ((otpSKE (k n)).castKeyMsg (hCK n)) b (congrFun hD n ▸ A n))) →
          AdmissibleAD A) ∧
      AdaptivelySecure L D_AD AdmissibleAD := by
  let S : ∀ n, SKEScheme (D n).CK (D n).CK (BitString (k n)) :=
    fun n ↦ (otpSKE (k n)).castKeyMsg (hCK n)
  let D_AD : ∀ n, DBEScheme (L n) := fun n ↦ gwTransform (D n) (S n)
  let AdmissibleAD : (∀ n, AdaptiveAdversary (D_AD n)) → Prop := fun A ↦
    ∀ b, AdmissibleSS (fun n ↦ gwSSReduction (D n) (S n) b (A n))
  refine ⟨D_AD, AdmissibleAD, ⟨rfl, fun _ h ↦ h⟩, ?_⟩
  have hS_key : ∀ n, (S n).genKey = PMF.uniformOfFintype (D n).CK := fun n ↦
    SKEScheme.castKeyMsg_genKey (hCK n) (otpSKE (k n)) rfl
  have hS_valid : ∀ n (m₀ m₁ : (D n).CK), (S n).validChallenge m₀ m₁ = true := fun n ↦
    SKEScheme.castKeyMsg_validChallenge (hCK n) (otpSKE (k n)) (fun _ _ ↦ rfl)
  have hSKE : OMISecure S (fun _ ↦ True) := fun B _ ↦ by
    have h0 : ∀ n, omiAdvantage (S n) (B n) = 0 := fun n ↦
      SKEScheme.castKeyMsg_omiAdvantage_eq_zero (hCK n) (otpSKE (k n))
        (otpSKE_omiAdvantage_eq_zero (k n)) (B n)
    exact negligible_zero.congr fun n ↦ (h0 n).symm
  exact gwTransform_adaptivelySecure D S hS_key hS_valid AdmissibleSS (fun _ ↦ True) AdmissibleAD
    hSS hSKE (fun b A hA ↦ hA b) (fun _ _ _ ↦ trivial)

/-- **Corollary (Adaptive Security of `DBE_AD`, Concrete Form)** (`main.tex:1096-1099`). -/
theorem dbeAD_adaptiveAdvantage_le (BG : CompositeBilinearGroup) (L : ℕ) (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    {CT : Type} (S : SKEScheme (BitString secParam) (BitString secParam) CT)
    (hS_key : S.genKey = PMF.uniformOfFintype (BitString secParam))
    (hS_valid : ∀ m₀ m₁ : BitString secParam, S.validChallenge m₀ m₁ = true)
    (A : AdaptiveAdversary (dbeAD BG L hL H S)) :
    adaptiveAdvantage (dbeAD BG L hL H S) A ≤
      2 * semiStaticAdvantage (dbeSS BG (2 * L) (by omega) H)
        (gwSSReduction (dbeSS BG (2 * L) (by omega) H) S false A) +
      2 * omiAdvantage S (gwSKEReduction (dbeSS BG (2 * L) (by omega) H) S false A) +
      2 * semiStaticAdvantage (dbeSS BG (2 * L) (by omega) H)
        (gwSSReduction (dbeSS BG (2 * L) (by omega) H) S true A) +
      2 * omiAdvantage S (gwSKEReduction (dbeSS BG (2 * L) (by omega) H) S true A) :=
  gwTransform_adaptiveAdvantage_le (dbeSS BG (2 * L) (by omega) H) S A hS_key hS_valid

/-- **Corollary (Adaptive Security of `DBE_AD`, Asymptotic Form)** (`main.tex:1096-1099`):
`DBE_AD` is adaptively secure if `DBE_SS` (with `2L` users) is semi-statically secure and `S` is
OMI-secure (and therefore under SD, GSD, and OMI via `dbeSS_semiStaticallySecure`). -/
theorem dbeAD_adaptivelySecure (P : AsymptoticDBEParams) {CT : ℕ → Type}
    (S : ∀ n, SKEScheme (BitString n) (BitString n) (CT n))
    (hS_key : ∀ n, (S n).genKey = PMF.uniformOfFintype (BitString n))
    (hS_valid : ∀ n (m₀ m₁ : BitString n), (S n).validChallenge m₀ m₁ = true)
    (AdmissibleSS : (∀ n, SemiStaticAdversary
      (dbeSS (P.BG n) (2 * P.L n) (by have := P.hL n; omega) (P.H n))) → Prop)
    (AdmissibleSKE : (∀ n, OMIAdversary (S n)) → Prop)
    (AdmissibleAD : (∀ n, AdaptiveAdversary (dbeAD (P.BG n) (P.L n) (P.hL n) (P.H n) (S n))) →
      Prop)
    (hSS : SemiStaticallySecure (fun n ↦ 2 * P.L n)
      (fun n ↦ dbeSS (P.BG n) (2 * P.L n) (by have := P.hL n; omega) (P.H n)) AdmissibleSS)
    (hSKE : OMISecure S AdmissibleSKE)
    (hRedSS : ∀ b A, AdmissibleAD A →
      AdmissibleSS (fun n ↦
        gwSSReduction (dbeSS (P.BG n) (2 * P.L n) (by have := P.hL n; omega) (P.H n))
          (S n) b (A n)))
    (hRedSKE : ∀ b A, AdmissibleAD A →
      AdmissibleSKE (fun n ↦
        gwSKEReduction (dbeSS (P.BG n) (2 * P.L n) (by have := P.hL n; omega) (P.H n))
          (S n) b (A n))) :
    AdaptivelySecure P.L
      (fun n ↦ dbeAD (P.BG n) (P.L n) (P.hL n) (P.H n) (S n)) AdmissibleAD :=
  gwTransform_adaptivelySecure
    (fun n ↦ dbeSS (P.BG n) (2 * P.L n) (by have := P.hL n; omega) (P.H n))
    S hS_key hS_valid AdmissibleSS AdmissibleSKE AdmissibleAD hSS hSKE hRedSS hRedSKE

/-! ### Part 3: Active-Adaptive to Adaptive Reduction (`lem:conv-ad-to-aa`) -/

/-- State machine for the exact reduction `aaToAdReduction` simulating an active-adaptive adversary
`A` inside the adaptive security experiment (`lem:conv-ad-to-aa`, `main.tex:591-594`). -/
inductive AAtoAdState (L : ℕ) (St : Type) where
  /-- Actively simulating `A` with remaining fuel `rem`, tracked honest set `kq`, and malicious
  set `mq`. -/
  | running (st : St) (rem : ℕ) (kq mq : Finset (Fin L))
  /-- Waiting for the adaptive challenger's response to a forwarded `keyGen` query. -/
  | waitKeyGen (st : St) (rem : ℕ) (kq mq : Finset (Fin L))
  /-- Waiting for the adaptive challenger's response to a forwarded `keyCorrupt` query. -/
  | waitKeyCorrupt (st : St) (rem : ℕ) (kq mq : Finset (Fin L))
  /-- Forwarded a valid challenge set disjoint from `mq`; ready for `guess`. -/
  | done (st : St)
  /-- `A` exhausted fuel or submitted a challenge intersecting `mq`; `guess` outputs a fair coin. -/
  | aborted

/-- Advance `A` locally through any malicious corruption queries and locally-rejected key generation
queries (`i ∈ kq ∪ mq`) until `A` emits a query to forward to the adaptive challenger or aborts. -/
@[expose] noncomputable def advanceActive {L : ℕ} {D : DBEScheme L}
    (A : ActiveAdaptiveAdversary D) :
    ℕ → A.State → Finset (Fin L) → Finset (Fin L) →
      PMF (AdaptiveQuery L × AAtoAdState L A.State)
  | 0, _, _, _ => PMF.pure (.challenge ∅, .aborted)
  | rem + 1, st, kq, mq =>
    (A.step st).bind fun ⟨q, st₁⟩ ↦
    match q with
    | .challenge Sstar =>
      if Disjoint Sstar mq then
        PMF.pure (.challenge Sstar, .done st₁)
      else
        PMF.pure (.challenge ∅, .aborted)
    | .keyGen i =>
      if i ∉ kq ∧ i ∉ mq then
        PMF.pure (.keyGen i, .waitKeyGen st₁ rem (insert i kq) mq)
      else
        (A.receive st₁ (.keyGen none)).bind fun st₂ ↦
          advanceActive A rem st₂ kq mq
    | .keyCorrupt i =>
      PMF.pure (.keyCorrupt i, .waitKeyCorrupt st₁ rem kq mq)
    | .maliciousCorrupt i _ =>
      if i ∉ kq ∧ i ∉ mq then
        (A.receive st₁ (.maliciousCorrupt true)).bind fun st₂ ↦
          advanceActive A rem st₂ kq (insert i mq)
      else
        (A.receive st₁ (.maliciousCorrupt false)).bind fun st₂ ↦
          advanceActive A rem st₂ kq mq

/-- Exact zero-loss reduction converting any active-adaptive adversary `A` into an adaptive
adversary `aaToAdReduction A` (`lem:conv-ad-to-aa`, `main.tex:591-594`). -/
noncomputable abbrev aaToAdReduction {L : ℕ} {D : DBEScheme L}
    (A : ActiveAdaptiveAdversary D) : AdaptiveAdversary D where
  State := AAtoAdState L A.State
  queryBound := A.queryBound + 1
  init pp := (A.init pp).map fun st₀ ↦ .running st₀ A.queryBound ∅ ∅
  step
    | .running st rem kq mq => advanceActive A rem st kq mq
    | _ => PMF.pure (.challenge ∅, .aborted)
  receive st resp :=
    match st, resp with
    | .waitKeyGen st₁ rem kq mq, .keyGen upk =>
      (A.receive st₁ (.keyGen upk)).map fun st₂ ↦ .running st₂ rem kq mq
    | .waitKeyCorrupt st₁ rem kq mq, .keyCorrupt usk =>
      (A.receive st₁ (.keyCorrupt usk)).map fun st₂ ↦ .running st₂ rem kq mq
    | _, _ => PMF.pure .aborted
  guess st ch ck :=
    match st with
    | .done stA => A.guess stA ch ck
    | _ => PMF.uniformOfFintype Bool

/-- Continuation helper for proving exact equivalence between `activeAdaptiveGame` and
`adaptiveGame (aaToAdReduction A)`. -/
private theorem runActive_eq_runAdaptive_aaToAd {L : ℕ} (D : DBEScheme L)
    (A : ActiveAdaptiveAdversary D) (pp : D.PP) :
    ∀ (rem outerFuel : ℕ), rem ≤ outerFuel →
    ∀ (st : A.State) (ostAA : ActiveAdaptiveOracleState D) (ostA : AdaptiveOracleState D),
      ostA.table = ostAA.table →
      ostA.corrupted = ostAA.corrupted →
      ((runActiveAdaptiveQueries D A pp rem st ostAA).bind fun res ↦
        match res with
        | none => PMF.uniformOfFintype Bool
        | some (st', ost', Sstar) =>
          if hS : ∀ j ∈ Sstar,
              (ost'.table j).isSome ∧ j ∉ ost'.corrupted ∧ (ost'.malicious j).isNone then
            let upks : (j : Fin L) → j ∈ Sstar → D.UPK :=
              fun j hj ↦ ((ost'.table j).get (hS j hj).1).2
            (D.encaps Sstar upks pp).bind fun ⟨ch, ck₀⟩ ↦
            (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
            (PMF.uniformOfFintype Bool).bind fun μ ↦
            (A.guess st' ch (if μ then ck₁ else ck₀)).map fun μ' ↦ (μ == μ')
          else PMF.uniformOfFintype Bool) =
      ((runAdaptiveQueries D (aaToAdReduction A) pp (outerFuel + 1)
          (.running st rem
            (Finset.univ.filter fun i ↦ (ostAA.table i).isSome)
            (Finset.univ.filter fun i ↦ (ostAA.malicious i).isSome)) ostA).bind fun res ↦
        match res with
        | none => PMF.uniformOfFintype Bool
        | some (st', ost', Sstar) =>
          if hS : ∀ j ∈ Sstar, (ost'.table j).isSome ∧ j ∉ ost'.corrupted then
            let upks : (j : Fin L) → j ∈ Sstar → D.UPK :=
              fun j hj ↦ ((ost'.table j).get (hS j hj).1).2
            (D.encaps Sstar upks pp).bind fun ⟨ch, ck₀⟩ ↦
            (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
            (PMF.uniformOfFintype Bool).bind fun μ ↦
            ((aaToAdReduction A).guess st' ch (if μ then ck₁ else ck₀)).map fun μ' ↦ (μ == μ')
          else PMF.uniformOfFintype Bool)
  | 0, outerFuel, _, st, ostAA, ostA, _, _ => by
    have habort : ∀ (ost : AdaptiveOracleState D),
        (if hS : ∀ j ∈ (∅ : Finset (Fin L)), (ost.table j).isSome ∧ j ∉ ost.corrupted then
          let upks : (j : Fin L) → j ∈ (∅ : Finset (Fin L)) → D.UPK :=
            fun j hj ↦ ((ost.table j).get (hS j hj).1).2
          (D.encaps ∅ upks pp).bind fun ⟨ch, ck₀⟩ ↦
          (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
          (PMF.uniformOfFintype Bool).bind fun μ ↦
          ((aaToAdReduction A).guess .aborted ch (if μ then ck₁ else ck₀)).map fun μ' ↦ (μ == μ')
        else PMF.uniformOfFintype Bool) = PMF.uniformOfFintype Bool := fun ost ↦ by
      rw [dite_eq_left (by simp)]
      have hbeq : ((PMF.uniformOfFintype Bool).bind fun μ ↦
          (PMF.uniformOfFintype Bool).map fun μ' ↦ (μ == μ')) = PMF.uniformOfFintype Bool := by
        have hc : ∀ μ : Bool, ((PMF.uniformOfFintype Bool).map fun μ' ↦ (μ == μ')) =
            ((PMF.uniformOfFintype Bool).map fun μ' ↦ (μ' == μ)) := fun μ ↦ by
          congr 1; funext μ'; exact Bool.beq_comm
        simp_rw [hc]
        exact Game.uniform_bool_bind_map_beq_const _
      dsimp only [aaToAdReduction]
      simp_rw [hbeq, PMF.bind_const]
    rw [runActiveAdaptiveQueries_zero, runAdaptiveQueries_succ]
    simp only [aaToAdReduction, advanceActive, PMF.pure_bind]
    exact (habort ostA).symm
  | rem + 1, outerFuel, hle, st, ostAA, ostA, htab, hcor => by
    have habort : ∀ (ost : AdaptiveOracleState D),
        (if hS : ∀ j ∈ (∅ : Finset (Fin L)), (ost.table j).isSome ∧ j ∉ ost.corrupted then
          let upks : (j : Fin L) → j ∈ (∅ : Finset (Fin L)) → D.UPK :=
            fun j hj ↦ ((ost.table j).get (hS j hj).1).2
          (D.encaps ∅ upks pp).bind fun ⟨ch, ck₀⟩ ↦
          (PMF.uniformOfFintype D.CK).bind fun ck₁ ↦
          (PMF.uniformOfFintype Bool).bind fun μ ↦
          ((aaToAdReduction A).guess .aborted ch (if μ then ck₁ else ck₀)).map fun μ' ↦ (μ == μ')
        else PMF.uniformOfFintype Bool) = PMF.uniformOfFintype Bool := fun ost ↦ by
      rw [dite_eq_left (by simp)]
      have hbeq : ((PMF.uniformOfFintype Bool).bind fun μ ↦
          (PMF.uniformOfFintype Bool).map fun μ' ↦ (μ == μ')) = PMF.uniformOfFintype Bool := by
        have hc : ∀ μ : Bool, ((PMF.uniformOfFintype Bool).map fun μ' ↦ (μ == μ')) =
            ((PMF.uniformOfFintype Bool).map fun μ' ↦ (μ' == μ)) := fun μ ↦ by
          congr 1; funext μ'; exact Bool.beq_comm
        simp_rw [hc]
        exact Game.uniform_bool_bind_map_beq_const _
      dsimp only [aaToAdReduction]
      simp_rw [hbeq, PMF.bind_const]
    rw [runActiveAdaptiveQueries_succ]
    conv_rhs =>
      rw [runAdaptiveQueries_succ]
      dsimp only [aaToAdReduction, advanceActive]
    simp only [PMF.bind_bind]
    congr 1; funext ⟨q, st₁⟩
    cases q with
    | challenge Sstar =>
      dsimp only
      by_cases hdisj : Disjoint Sstar (Finset.univ.filter fun i ↦ (ostAA.malicious i).isSome)
      · simp only [hdisj, ↓reduceIte, PMF.pure_bind]
        have hiff : (∀ j ∈ Sstar,
            (ostAA.table j).isSome = true ∧ j ∉ ostAA.corrupted ∧
              (ostAA.malicious j).isNone = true) ↔
            (∀ j ∈ Sstar, (ostA.table j).isSome = true ∧ j ∉ ostA.corrupted) := by
          rw [htab, hcor]
          refine ⟨fun h j hj ↦ ⟨(h j hj).1, (h j hj).2.1⟩, fun h j hj ↦ ?_⟩
          refine ⟨(h j hj).1, (h j hj).2, ?_⟩
          have hnotm : j ∉ Finset.univ.filter fun i ↦ (ostAA.malicious i).isSome :=
            Finset.disjoint_left.mp hdisj hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hnotm
          cases hm : ostAA.malicious j <;> simp_all
        by_cases hA : ∀ j ∈ Sstar, (ostA.table j).isSome = true ∧ j ∉ ostA.corrupted
        · rw [dite_eq_left (hiff.mpr hA), dite_eq_left hA]
          have hupk : (fun (j : Fin L) (hj : j ∈ Sstar) ↦
              ((ostAA.table j).get (hiff.mpr hA j hj).1).2) =
              fun j hj ↦ ((ostA.table j).get (hA j hj).1).2 := by
            funext j hj; simp [htab]
          rw [hupk]
        · rw [dite_eq_right (fun h ↦ hA (hiff.mp h)), dite_eq_right hA]
      · simp only [hdisj, ↓reduceIte, PMF.pure_bind]
        have hfail : ¬ ∀ j ∈ Sstar,
            (ostAA.table j).isSome = true ∧ j ∉ ostAA.corrupted ∧
              (ostAA.malicious j).isNone = true := by
          intro h
          apply hdisj
          rw [Finset.disjoint_left]
          intro j hj hmj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmj
          have hnone := (h j hj).2.2
          cases hm : ostAA.malicious j <;> simp_all
        rw [dite_eq_right hfail]
        exact (habort ostA).symm
    | keyGen i =>
      dsimp only
      have hcond_iff :
          ((ostAA.table i).isNone && (ostAA.malicious i).isNone) = true ↔
            (i ∉ Finset.univ.filter (fun j ↦ (ostAA.table j).isSome) ∧
             i ∉ Finset.univ.filter (fun j ↦ (ostAA.malicious j).isSome)) := by
        cases h1 : ostAA.table i <;> cases h2 : ostAA.malicious i <;> simp [h1, h2]
      by_cases hc : i ∉ Finset.univ.filter (fun j ↦ (ostAA.table j).isSome) ∧
          i ∉ Finset.univ.filter (fun j ↦ (ostAA.malicious j).isSome)
      · have htrue := hcond_iff.mpr hc
        have hnoneA : ostA.table i = none := by
          rw [htab]; cases h : ostAA.table i <;> simp_all
        simp only [htrue, ite_eq_left hc, ↓reduceIte, PMF.pure_bind, hnoneA, PMF.bind_bind,
          PMF.bind_map, Function.comp_def]
        congr 1; funext ⟨usk, upk⟩
        congr 1; funext st₂
        cases outerFuel with
        | zero => omega
        | succ outer' =>
          have hkq_upd : insert i (Finset.univ.filter fun j ↦ (ostAA.table j).isSome) =
              Finset.univ.filter fun j ↦
                (Function.update ostAA.table i (some (usk, upk)) j).isSome := by
            ext j; by_cases hji : j = i
            · subst hji; simp
            · simp [hji]
          rw [hkq_upd]
          exact runActive_eq_runAdaptive_aaToAd D A pp rem outer' (by omega) st₂
            ⟨Function.update ostAA.table i (some (usk, upk)), ostAA.corrupted, ostAA.malicious⟩
            ⟨Function.update ostA.table i (some (usk, upk)), ostA.corrupted⟩
            (by rw [htab]) hcor
      · have hfalse : ((ostAA.table i).isNone && (ostAA.malicious i).isNone) = false :=
          Bool.eq_false_iff.mpr fun h ↦ hc (hcond_iff.mp h)
        simp only [hfalse, Bool.false_eq_true, ite_eq_right hc, ↓reduceIte, PMF.bind_bind]
        congr 1; funext st₂
        have hstep := runActive_eq_runAdaptive_aaToAd D A pp rem outerFuel (by omega) st₂ ostAA ostA
          htab hcor
        simpa only [runAdaptiveQueries_succ, aaToAdReduction, PMF.bind_bind] using hstep
    | keyCorrupt i =>
      dsimp only
      simp only [PMF.pure_bind, htab, hcor]
      by_cases hic : i ∈ ostAA.corrupted
      · simp only [hic, ↓reduceIte, PMF.bind_bind, PMF.bind_map, Function.comp_def]
        congr 1; funext st₂
        cases outerFuel with
        | zero => omega
        | succ outer' =>
          exact runActive_eq_runAdaptive_aaToAd D A pp rem outer' (by omega) st₂ ostAA ostA
            htab hcor
      · simp only [hic, ↓reduceIte]
        cases hi : ostAA.table i with
        | none =>
          simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
          congr 1; funext st₂
          cases outerFuel with
          | zero => omega
          | succ outer' =>
            exact runActive_eq_runAdaptive_aaToAd D A pp rem outer' (by omega) st₂ ostAA ostA
              htab hcor
        | some p =>
          simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
          congr 1; funext st₂
          cases outerFuel with
          | zero => omega
          | succ outer' =>
            exact runActive_eq_runAdaptive_aaToAd D A pp rem outer' (by omega) st₂
              ⟨ostAA.table, insert i ostAA.corrupted, ostAA.malicious⟩
              ⟨ostAA.table, insert i ostAA.corrupted⟩ rfl rfl
    | maliciousCorrupt i upk =>
      dsimp only
      have hcond_iff :
          ((ostAA.table i).isNone && (ostAA.malicious i).isNone) = true ↔
            (i ∉ Finset.univ.filter (fun j ↦ (ostAA.table j).isSome) ∧
             i ∉ Finset.univ.filter (fun j ↦ (ostAA.malicious j).isSome)) := by
        cases h1 : ostAA.table i <;> cases h2 : ostAA.malicious i <;> simp [h1, h2]
      by_cases hc : i ∉ Finset.univ.filter (fun j ↦ (ostAA.table j).isSome) ∧
          i ∉ Finset.univ.filter (fun j ↦ (ostAA.malicious j).isSome)
      · have htrue := hcond_iff.mpr hc
        simp only [htrue, ite_eq_left hc, ↓reduceIte, PMF.bind_bind]
        congr 1; funext st₂
        have hmq_upd : insert i (Finset.univ.filter fun j ↦ (ostAA.malicious j).isSome) =
            Finset.univ.filter fun j ↦
              (Function.update ostAA.malicious i (some upk) j).isSome := by
          ext j; by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        rw [hmq_upd]
        have hstep := runActive_eq_runAdaptive_aaToAd D A pp rem outerFuel (by omega) st₂
          ⟨ostAA.table, ostAA.corrupted, Function.update ostAA.malicious i (some upk)⟩
          ostA htab hcor
        simpa only [runAdaptiveQueries_succ, aaToAdReduction, PMF.bind_bind] using hstep
      · have hfalse : ((ostAA.table i).isNone && (ostAA.malicious i).isNone) = false :=
          Bool.eq_false_iff.mpr fun h ↦ hc (hcond_iff.mp h)
        simp only [hfalse, Bool.false_eq_true, ite_eq_right hc, ↓reduceIte, PMF.bind_bind]
        congr 1; funext st₂
        have hstep := runActive_eq_runAdaptive_aaToAd D A pp rem outerFuel (by omega) st₂ ostAA ostA
          htab hcor
        simpa only [runAdaptiveQueries_succ, aaToAdReduction, PMF.bind_bind] using hstep

/-- **Lemma `lem:conv-ad-to-aa` (Exact Game Identity)** (`main.tex:591-594`):
`activeAdaptiveGame D A = adaptiveGame D (aaToAdReduction A)` with zero loss. -/
theorem activeAdaptiveGame_eq_adaptiveGame_aaToAdReduction {L : ℕ} (D : DBEScheme L)
    (A : ActiveAdaptiveAdversary D) :
    activeAdaptiveGame D A = adaptiveGame D (aaToAdReduction A) := by
  rw [activeAdaptiveGame_eq_bind, adaptiveGame_eq_bind]
  congr 1; funext pp
  rw [PMF.bind_map]
  congr 1; funext st₀
  have h0 := runActive_eq_runAdaptive_aaToAd D A pp A.queryBound A.queryBound le_rfl st₀
    ⟨fun _ ↦ none, ∅, fun _ ↦ none⟩ ⟨fun _ ↦ none, ∅⟩ rfl rfl
  simp only [Option.isSome_none, Bool.false_eq_true, Finset.filter_false] at h0
  dsimp only [Function.comp_def]
  refine Eq.trans (by congr 1) (h0.trans ?_)
  congr 1; funext res
  rcases res with _ | ⟨st, ost, Sstar⟩
  · rfl
  · by_cases h : ∀ j ∈ Sstar, (ost.table j).isSome = true ∧ j ∉ ost.corrupted
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h]

/-- **Lemma `lem:conv-ad-to-aa` (Exact Advantage Identity)** (`main.tex:591-594`). -/
theorem activeAdaptiveAdvantage_eq_adaptiveAdvantage {L : ℕ} (D : DBEScheme L)
    (A : ActiveAdaptiveAdversary D) :
    activeAdaptiveAdvantage D A = adaptiveAdvantage D (aaToAdReduction A) := by
  rw [activeAdaptiveAdvantage_eq_guessingAdvantage, adaptiveAdvantage_eq_guessingAdvantage,
    activeAdaptiveGame_eq_adaptiveGame_aaToAdReduction]

/-- **Lemma `lem:conv-ad-to-aa` (Asymptotic Form)** (`main.tex:591-594`): any adaptively secure DBE
scheme family is also active-adaptively secure. -/
theorem activeAdaptivelySecure_of_adaptivelySecure {L : ℕ → ℕ} (D : ∀ n, DBEScheme (L n))
    (AdmissibleAD : (∀ n, AdaptiveAdversary (D n)) → Prop)
    (AdmissibleAA : (∀ n, ActiveAdaptiveAdversary (D n)) → Prop)
    (hAD : AdaptivelySecure L D AdmissibleAD)
    (hRed : ∀ A, AdmissibleAA A → AdmissibleAD (fun n ↦ aaToAdReduction (A n))) :
    ActiveAdaptivelySecure L D AdmissibleAA := by
  intro A hA
  exact (hAD _ (hRed A hA)).congr fun n ↦ by
    dsimp only
    rw [activeAdaptiveGame_eq_adaptiveGame_aaToAdReduction]

/-- **Corollary (Active-Adaptive Security of `DBE_AD`, Concrete Form)** (`main.tex:1104-1107`). -/
theorem dbeAD_activeAdaptiveAdvantage_le (BG : CompositeBilinearGroup) (L : ℕ) (hL : 0 < L)
    {secParam : ℕ} (H : PairwiseIndependentHashFamily BG.GT (BitString secParam))
    {CT : Type} (S : SKEScheme (BitString secParam) (BitString secParam) CT)
    (hS_key : S.genKey = PMF.uniformOfFintype (BitString secParam))
    (hS_valid : ∀ m₀ m₁ : BitString secParam, S.validChallenge m₀ m₁ = true)
    (A : ActiveAdaptiveAdversary (dbeAD BG L hL H S)) :
    activeAdaptiveAdvantage (dbeAD BG L hL H S) A ≤
      2 * semiStaticAdvantage (dbeSS BG (2 * L) (by omega) H)
        (gwSSReduction (dbeSS BG (2 * L) (by omega) H) S false (aaToAdReduction A)) +
      2 * omiAdvantage S
        (gwSKEReduction (dbeSS BG (2 * L) (by omega) H) S false (aaToAdReduction A)) +
      2 * semiStaticAdvantage (dbeSS BG (2 * L) (by omega) H)
        (gwSSReduction (dbeSS BG (2 * L) (by omega) H) S true (aaToAdReduction A)) +
      2 * omiAdvantage S
        (gwSKEReduction (dbeSS BG (2 * L) (by omega) H) S true (aaToAdReduction A)) := by
  rw [activeAdaptiveAdvantage_eq_adaptiveAdvantage]
  exact dbeAD_adaptiveAdvantage_le BG L hL H S hS_key hS_valid (aaToAdReduction A)

/-- **Corollary (Active-Adaptive Security of `DBE_AD`, Asymptotic Form)** (`main.tex:1104-1107`):
`DBE_AD` is active-adaptively secure whenever it is adaptively secure. -/
theorem dbeAD_activeAdaptivelySecure (P : AsymptoticDBEParams) {CT : ℕ → Type}
    (S : ∀ n, SKEScheme (BitString n) (BitString n) (CT n))
    (AdmissibleAD : (∀ n, AdaptiveAdversary (dbeAD (P.BG n) (P.L n) (P.hL n) (P.H n) (S n))) →
      Prop)
    (AdmissibleAA : (∀ n, ActiveAdaptiveAdversary
      (dbeAD (P.BG n) (P.L n) (P.hL n) (P.H n) (S n))) → Prop)
    (hAD : AdaptivelySecure P.L
      (fun n ↦ dbeAD (P.BG n) (P.L n) (P.hL n) (P.H n) (S n)) AdmissibleAD)
    (hRed : ∀ A, AdmissibleAA A → AdmissibleAD (fun n ↦ aaToAdReduction (A n))) :
    ActiveAdaptivelySecure P.L
      (fun n ↦ dbeAD (P.BG n) (P.L n) (P.hL n) (P.H n) (S n)) AdmissibleAA :=
  activeAdaptivelySecure_of_adaptivelySecure
    (fun n ↦ dbeAD (P.BG n) (P.L n) (P.hL n) (P.H n) (S n)) AdmissibleAD AdmissibleAA hAD hRed

/-! ### Part 4: Joint Non-Degenerate Non-Vacuity Witnesses -/

/-- Pick a prime strictly larger than `m`. -/
private noncomputable def nextPrimeAbove (m : ℕ) : {p : ℕ // m < p ∧ Nat.Prime p} :=
  let h := Nat.exists_infinite_primes (m + 1)
  ⟨Classical.choose h, by
    have ⟨hge, hp⟩ := Classical.choose_spec h
    exact ⟨by omega, hp⟩⟩

/-- Explicit infinite non-degenerate instance of `AsymptoticDBEParams`: for every security
parameter `n`, picks distinct primes `p₂(n) > 2^(2n + 4)`, `p₁(n) > p₂(n)`, `p₃(n) > p₁(n)`,
uses `zmodBilinearGroup (p₁ n) (p₂ n) (p₃ n)`, `L(n) = n + 1`, and `affineHashFamily`. -/
noncomputable def canonicalAsymptoticDBEParams : AsymptoticDBEParams where
  BG n :=
    let q₂ := nextPrimeAbove (2 ^ (2 * n + 4))
    let q₁ := nextPrimeAbove q₂.1
    let q₃ := nextPrimeAbove q₁.1
    zmodBilinearGroup q₁.1 q₂.1 q₃.1 q₁.2.2 q₂.2.2 q₃.2.2
      (by have := q₁.2.1; omega)
      (by have := q₃.2.1; omega)
      (by have := q₁.2.1; have := q₃.2.1; omega)
  L n := n + 1
  hL n := Nat.succ_pos n
  hL_poly := polynomiallyBounded_iff_le.mpr ⟨1, 1, fun n ↦ by simp⟩
  H n :=
    let q₂ := nextPrimeAbove (2 ^ (2 * n + 4))
    let q₁ := nextPrimeAbove q₂.1
    let q₃ := nextPrimeAbove q₁.1
    affineHashFamily
      (zmodBilinearGroup q₁.1 q₂.1 q₃.1 q₁.2.2 q₂.2.2 q₃.2.2
        (by have := q₁.2.1; omega)
        (by have := q₃.2.1; omega)
        (by have := q₁.2.1; have := q₃.2.1; omega)).GT n
  hEntropy := by
    refine negligible_of_le (negligible_geometric (ratio := (2⁻¹ : ℝ≥0)) (by norm_num)) fun n ↦ ?_
    have hgt : 2 ^ (2 * n + 4) < (nextPrimeAbove (2 ^ (2 * n + 4))).1 :=
      (nextPrimeAbove (2 ^ (2 * n + 4))).2.1
    have hpow : (2 : ℕ) ^ n * 2 ^ n ≤ (nextPrimeAbove (2 ^ (2 * n + 4))).1 := by
      have h1 : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
      have h2 : 2 ^ (2 * n) ≤ 2 ^ (2 * n + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    change ((2 ^ n : ℝ≥0) / ((nextPrimeAbove (2 ^ (2 * n + 4))).1 : ℝ≥0)) ≤ (2⁻¹ : ℝ≥0) ^ n
    rw [inv_pow, div_le_iff₀ (by exact_mod_cast (nextPrimeAbove _).2.2.pos), mul_comm,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact_mod_cast hpow

/-- Generic honest-key correctness of `dbeAD` with `otpSKE` for any `AsymptoticDBEParams`. -/
private theorem dbeAD_otpSKE_honestCorrect (P : AsymptoticDBEParams) (n : ℕ) :
    (dbeAD (P.BG n) (P.L n) (P.hL n) (P.H n) (otpSKE n)).HonestCorrect :=
  gwTransform_honestCorrect
    (dbeSS (P.BG n) (2 * P.L n) (by have := P.hL n; omega) (P.H n))
    (otpSKE n)
    (dbeSS_honestCorrect (P.BG n) (2 * P.L n) (by have := P.hL n; omega) (P.H n))
    (otpSKE_correct n)
    (fun ck ↦ PMF.mem_support_uniformOfFintype ck)

/-- Joint non-degenerate non-vacuity witness showing that `canonicalAsymptoticDBEParams` together
with `otpSKE` simultaneously satisfy `AsymptoticDBEParams`, honest-key correctness of both `dbeSS`
and `dbeAD` (with nontrivial `L n ≥ 2` for `n ≥ 1`), `SKEScheme.Correct`, uniform key generation,
all-pair challenge admissibility, and unconditional `OMISecure` across all adversaries. -/
theorem dbeSS_dbeAD_joint_nonvacuity :
    ∃ (P : AsymptoticDBEParams),
      (∀ n, 1 ≤ n → 2 ≤ P.L n) ∧
      (∀ n, (dbeSS (P.BG n) (P.L n) (P.hL n) (P.H n)).HonestCorrect) ∧
      (∀ n, (dbeAD (P.BG n) (P.L n) (P.hL n) (P.H n) (otpSKE n)).HonestCorrect) ∧
      (∀ n, (otpSKE n).Correct) ∧
      (∀ n, (otpSKE n).genKey = PMF.uniformOfFintype (BitString n)) ∧
      (∀ n (m₀ m₁ : BitString n), (otpSKE n).validChallenge m₀ m₁ = true) ∧
      OMISecure otpSKE (fun _ ↦ True) := by
  refine ⟨canonicalAsymptoticDBEParams, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn; change 2 ≤ n + 1; omega
  · intro n; exact dbeSS_honestCorrect _ _ _ _
  · intro n; exact dbeAD_otpSKE_honestCorrect canonicalAsymptoticDBEParams n
  · intro n; exact otpSKE_correct n
  · intro _; rfl
  · intro _ _ _; rfl
  · intro A _
    exact negligible_zero.congr fun n ↦ (otpSKE_omiAdvantage_eq_zero n (A n)).symm

end Papers.arxiv_2505_17527

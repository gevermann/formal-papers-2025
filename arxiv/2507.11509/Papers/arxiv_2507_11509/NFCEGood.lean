module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.NFCEStructure
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Good Strategy Profiles and Value-3 Plan Characterization in `G_Φ`

Formalization of `rem:getGoodProfile`, `prop:invalidprofile`, and `cor:value1plan` from
`sec_lower_bound_PSPACE.tex`, together with pure-profile realization and payoff helpers for
`nfceHardGame Φ`.
-/

public section

namespace Papers.arxiv_2507_11509

open Cslib.GameTheory Finset

/-! ### Pure-Profile Realization and Payoff Helpers -/

/-- Boolean indicator deciding whether pure profile `s` is consistent with the path to node `v`. -/
noncomputable def nfceMatchesProfile (G : EFG) (s : G.PureProfile) (v : ℕ) : Bool := by
  classical exact decide (G.matchesNode s v)

/-- `nfceMatchesProfile G s v = true` iff `G.matchesNode s v`. -/
theorem nfceMatchesProfile_eq_true_iff {G : EFG} {s : G.PureProfile} {v : ℕ} :
    nfceMatchesProfile G s v = true ↔ G.matchesNode s v := by
  classical simp [nfceMatchesProfile]

private theorem indNode_eq_ite_nfceMatchesProfile (G : EFG) (s : G.PureProfile) (v : ℕ) :
    G.indNode s v = if nfceMatchesProfile G s v then 1 else 0 := by
  classical
  rw [G.indNode_eq_ite]
  by_cases h : G.matchesNode s v
  · simp [h, nfceMatchesProfile_eq_true_iff.mpr h]
  · have hf : nfceMatchesProfile G s v = false := by
      cases hm : nfceMatchesProfile G s v with
      | false => rfl
      | true => exact absurd (nfceMatchesProfile_eq_true_iff.mp hm) h
    simp [h, hf]

/-- Expected payoff of player `p` under a single pure profile `s`. -/
@[expose] noncomputable def nfcePurePayoff (G : EFG) (p : ℕ) (s : G.PureProfile) : ℝ :=
  ∑ v : Fin G.nodes.length,
    if G.isLeaf v.1 && nfceMatchesProfile G s v.1 then
      (G.chanceReach v.1 : ℝ) * (G.payoff v.1 p : ℝ)
    else 0

private theorem nfcePurePayoff_eq_sum_leaves (G : EFG) (p : ℕ) (s : G.PureProfile) :
    nfcePurePayoff G p s = ∑ v ∈ G.leaves,
      (G.chanceReach v.1 : ℝ) * (G.payoff v.1 p : ℝ) * G.indNode s v.1 := by
  unfold nfcePurePayoff; simp only [EFG.leaves_eq]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [indNode_eq_ite_nfceMatchesProfile]
  cases G.isLeaf v.1 <;> cases nfceMatchesProfile G s v.1 <;> simp

/-- `EFG.expPayoff` expressed as the `μ`-weighted average of `nfcePurePayoff`. -/
theorem nfceExpPayoff_eq_sum_purePayoff (G : EFG) (μ : G.PureProfile → ℝ)
    (i : Fin G.numPlayers) :
    G.expPayoff μ i = ∑ s : G.PureProfile, μ s * nfcePurePayoff G i.1 s := by
  simp only [EFG.expPayoff_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [nfcePurePayoff_eq_sum_leaves, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by ring

/-- `EFG.expPayoff` of a Dirac pure plan equals `nfcePurePayoff`. -/
theorem nfceExpPayoff_purePlan_eq_purePayoff (G : EFG) (s : G.PureProfile)
    (i : Fin G.numPlayers) :
    G.expPayoff (G.purePlan s) i = nfcePurePayoff G i.1 s := by
  classical
  rw [nfceExpPayoff_eq_sum_purePayoff]
  simp [EFG.purePlan_apply]

/-- Unnormalized NFCE characterization written directly in terms of `nfcePurePayoff`. -/
theorem nfce_isNFCE_iff_purePayoff (G : EFG) (μ : G.PureProfile → ℝ) :
    G.IsNFCE μ ↔ IsMixedStrategy μ ∧
      ∀ (i : Fin G.numPlayers) (α β : G.PureStrategy i),
        (∑ s : G.PureProfile,
          if s i = α then μ s * nfcePurePayoff G i.1 (Function.update s i β) else 0) ≤
        (∑ s : G.PureProfile,
          if s i = α then μ s * nfcePurePayoff G i.1 s else 0) := by
  classical
  rw [G.isNFCE_iff_unnormalized]
  refine and_congr_right fun _ => forall₃_congr fun i α β => ?_
  have h1 : (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        (if σ i = α then μ σ else 0) * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          G.indNode σ v.1) =
      ∑ s : G.PureProfile, if s i = α then μ s * nfcePurePayoff G i.1 s else 0 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with h
    · rw [nfcePurePayoff_eq_sum_leaves, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    · simp
  have h2 : (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        (if σ i = α then μ σ else 0) * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          G.indNode (G.updateProfile σ β) v.1) =
      ∑ s : G.PureProfile,
        if s i = α then μ s * nfcePurePayoff G i.1 (Function.update s i β) else 0 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with h
    · rw [nfcePurePayoff_eq_sum_leaves, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by simp [EFG.updateProfile_eq]; ring
    · simp
  rw [h1, h2]

/-! ### Good Strategy Profiles (`rem:getGoodProfile`) -/

/-- A pure strategy profile `s` of `nfceHardGame Φ` is a **good strategy profile** for term index
`k < Φ.terms.length` if:
1. every universal player `j + 2` plays `✓` (action `2`) at its uncertainty info set `2 * j + 1`;
2. every universal player `j + 2` agrees with player `0` on every earlier variable `z < 2 * j + 1`;
3. the formula player `1` chooses term `k`, and `profileAssign Φ s` satisfies `Φ.terms[k]`. -/
@[expose] def GoodProfileFor {Φ : PrenexDNF} (hwf : Φ.WellFormed)
    (s : (nfceHardGame Φ).PureProfile) (k : ℕ) : Prop :=
  ∃ hk : k < Φ.terms.length,
    (s ⟨1, by simp [nfceHardGame_numPlayers]⟩ ⟨0, mem_infoSetsList_F hwf⟩).1 = k ∧
    dnfTermSat (extendAssign (profileAssign Φ s)) (Φ.terms[k]'hk) ∧
    (∀ (j : Fin Φ.numRounds),
      (s ⟨j.1 + 2, by simp [nfceHardGame_numPlayers]⟩
        ⟨2 * j.1 + 1, mem_infoSetsList_U Φ j.2 le_rfl⟩).1 = 2) ∧
    (∀ (j : Fin Φ.numRounds) (z : ℕ) (hz : z < 2 * j.1 + 1),
      (s ⟨j.1 + 2, by simp [nfceHardGame_numPlayers]⟩
        ⟨z, mem_infoSetsList_U Φ j.2 (by omega)⟩).1 =
      (profileAssign Φ s ⟨z, by omega⟩).toNat)

/-- A pure strategy profile `s` of `nfceHardGame Φ` is **good** if it is good for some term `k`. -/
@[expose] def GoodProfile {Φ : PrenexDNF} (hwf : Φ.WellFormed)
    (s : (nfceHardGame Φ).PureProfile) : Prop :=
  ∃ k, GoodProfileFor hwf s k

private theorem nfce_profile_val_congr {G : EFG} (s : G.PureProfile)
    {p₁ p₂ : Fin G.numPlayers} {I₁ : G.InfoSet p₁} {I₂ : G.InfoSet p₂}
    (hp : p₁.1 = p₂.1) (hI : I₁.1 = I₂.1) : (s p₁ I₁).1 = (s p₂ I₂).1 := by
  obtain ⟨p₁, hp₁⟩ := p₁; obtain ⟨p₂, hp₂⟩ := p₂; dsimp at hp; subst hp
  obtain ⟨I₁, hI₁⟩ := I₁; obtain ⟨I₂, hI₂⟩ := I₂; dsimp at hI; subst hI
  rfl

/-- **Remark (`rem:getGoodProfile`)**: Given an assignment `θ : Fin (2 * n) → Bool` and a term
index `k < Φ.terms.length` satisfied by `θ`, there exists a unique good strategy profile `s` for
`k` such that `profileAssign Φ s = θ`. -/
theorem rem_getGoodProfile {Φ : PrenexDNF} (hwf : Φ.WellFormed)
    (θ : Fin (2 * Φ.numRounds) → Bool) {k : ℕ} (hk : k < Φ.terms.length)
    (hsat : dnfTermSat (extendAssign θ) Φ.terms[k]) :
    ∃! s : (nfceHardGame Φ).PureProfile, GoodProfileFor hwf s k ∧ profileAssign Φ s = θ := by
  let s₀ : (nfceHardGame Φ).PureProfile := fun p I =>
    if hp0 : p.1 = 0 then
      have hI_mem : I.1 ∈ (nfceHardGame Φ).infoSetsList 0 := hp0 ▸ I.2
      ⟨(θ ⟨I.1, infoSetsList_A_lt hI_mem⟩).toNat, by
        have har : (nfceHardGame Φ).arity p.1 I.1 = 2 :=
          (congrArg (fun q => (nfceHardGame Φ).arity q I.1) hp0).trans
            (nfce_arity_A hwf (infoSetsList_A_lt hI_mem))
        rw [har]; cases θ ⟨I.1, infoSetsList_A_lt hI_mem⟩ <;> simp⟩
    else if hp1 : p.1 = 1 then
      have hI_mem : I.1 ∈ (nfceHardGame Φ).infoSetsList 1 := hp1 ▸ I.2
      ⟨k, by
        have hI0 : I.1 = 0 := infoSetsList_F_eq hI_mem
        have har : (nfceHardGame Φ).arity p.1 I.1 = Φ.terms.length :=
          (congrArg₂ (nfceHardGame Φ).arity hp1 hI0).trans (nfce_arity_F hwf)
        rw [har]; exact hk⟩
    else
      have hj : p.1 - 2 < Φ.numRounds := by
        have hp := p.2; simp only [nfceHardGame_numPlayers] at hp; omega
      have hpeq : p.1 = p.1 - 2 + 2 := by omega
      have hI_mem : I.1 ∈ (nfceHardGame Φ).infoSetsList (p.1 - 2 + 2) := hpeq ▸ I.2
      have hIle : I.1 ≤ 2 * (p.1 - 2) + 1 := infoSetsList_U_le hj hI_mem
      if hIeq : I.1 = 2 * (p.1 - 2) + 1 then
        ⟨2, by
          have har : (nfceHardGame Φ).arity p.1 I.1 = 3 :=
            (congrArg₂ (nfceHardGame Φ).arity hpeq hIeq).trans (nfce_arity_U_unc hwf hj)
          rw [har]; omega⟩
      else
        ⟨(θ ⟨I.1, by omega⟩).toNat, by
          have har : (nfceHardGame Φ).arity p.1 I.1 = 2 :=
            (congrArg (fun q => (nfceHardGame Φ).arity q I.1) hpeq).trans
              (nfce_arity_U_know hwf hj (z := I.1) (by omega))
          rw [har]; cases θ ⟨I.1, by omega⟩ <;> simp⟩
  have hassign : profileAssign Φ s₀ = θ := by
    funext z
    simp only [profileAssign_apply]
    simp only [s₀, ↓reduceDIte]
    cases θ z <;> rfl
  have hs₀_good : GoodProfileFor hwf s₀ k := by
    refine ⟨hk, ?_, hassign ▸ hsat, ?_, ?_⟩
    · simp [s₀]
    · intro j
      simp [s₀]
    · intro j z hz
      rw [hassign]
      simp only [s₀, show j.1 + 2 ≠ 0 by omega, show j.1 + 2 ≠ 1 by omega, ↓reduceDIte,
        Nat.add_sub_cancel, show z ≠ 2 * j.1 + 1 by omega]
  refine ⟨s₀, ⟨hs₀_good, hassign⟩, ?_⟩
  rintro s ⟨⟨_, hF, _, hUunc, hUknow⟩, hass⟩
  funext ⟨pv, hpv⟩ ⟨Iv, hIv⟩
  apply Fin.ext
  by_cases hp0 : pv = 0
  · subst hp0
    have hz : Iv < 2 * Φ.numRounds := infoSetsList_A_lt hIv
    have hθz := congrFun hass ⟨Iv, hz⟩
    simp only [profileAssign_apply] at hθz
    have hlt : (s ⟨0, hpv⟩ ⟨Iv, hIv⟩).1 < 2 :=
      lt_of_lt_of_eq (s ⟨0, hpv⟩ ⟨Iv, hIv⟩).2 (nfce_arity_A hwf hz)
    simp only [s₀, ↓reduceDIte]
    rw [← hθz]
    interval_cases (s ⟨0, hpv⟩ ⟨Iv, hIv⟩).1 <;> simp
  · by_cases hp1 : pv = 1
    · subst hp1
      have hI0 : Iv = 0 := infoSetsList_F_eq hIv
      subst hI0
      simp [s₀, hF]
    · have hj : pv - 2 < Φ.numRounds := by
        simp only [nfceHardGame_numPlayers] at hpv; omega
      have hpeq : pv = (pv - 2) + 2 := by omega
      have hIle : Iv ≤ 2 * (pv - 2) + 1 :=
        infoSetsList_U_le hj (hpeq ▸ hIv)
      by_cases hIeq : Iv = 2 * (pv - 2) + 1
      · have hact := hUunc ⟨pv - 2, hj⟩
        have hEqs : (s ⟨pv, hpv⟩ ⟨Iv, hIv⟩).1 =
            (s ⟨(pv - 2) + 2, by simp only [nfceHardGame_numPlayers]; omega⟩
              ⟨2 * (pv - 2) + 1, mem_infoSetsList_U Φ hj le_rfl⟩).1 :=
          nfce_profile_val_congr s hpeq hIeq
        rw [hEqs, hact]
        simp [s₀, hp0, hp1, hIeq]
      · have hzlt : Iv < 2 * (pv - 2) + 1 := by omega
        have hk' := hUknow ⟨pv - 2, hj⟩ Iv hzlt
        rw [hass] at hk'
        have hEqs : (s ⟨pv, hpv⟩ ⟨Iv, hIv⟩).1 =
            (s ⟨(pv - 2) + 2, by simp only [nfceHardGame_numPlayers]; omega⟩
              ⟨Iv, mem_infoSetsList_U Φ hj (by omega)⟩).1 :=
          nfce_profile_val_congr s hpeq rfl
        rw [hEqs, hk']
        simp [s₀, hp0, hp1, hIeq]

/-! ### Exact Pure-Profile Realization and Leaf Social Welfare -/

/-- Exact pure-profile match condition at a formula leaf `nfceFLeaf`. -/
theorem nfce_matches_FLeaf {Φ : PrenexDNF} (hwf : Φ.WellFormed)
    (s : (nfceHardGame Φ).PureProfile) {z k : ℕ} (hz : z < 2 * Φ.numRounds)
    (b : Bool) (hk : k < Φ.terms.length) :
    nfceMatchesProfile (nfceHardGame Φ) s (nfceFLeaf Φ.numRounds Φ.terms.length z b k) = true ↔
      profileAssign Φ s ⟨z, hz⟩ = b ∧
      (s ⟨1, by simp [nfceHardGame]⟩ ⟨0, mem_infoSetsList_F hwf⟩).1 = k := by
  have hrp : (nfceHardGame Φ).rootPath (nfceFLeaf Φ.numRounds Φ.terms.length z b k) =
      [(0, z), (nfceANode z, b.toNat), (nfceCNode Φ.numRounds z b, 0),
       (nfceFNode Φ.numRounds z b, k)] := by
    rw [(nfceHardGame Φ).rootPath_eq_of_parent (nfce_parent?_FLeaf hwf hz b hk),
      (nfceHardGame Φ).rootPath_eq_of_parent (nfce_parent?_F hwf hz b),
      (nfceHardGame Φ).rootPath_eq_of_parent (nfce_parent?_C hwf hz b),
      (nfceHardGame Φ).rootPath_eq_of_parent (nfce_parent?_A hwf hz),
      (nfceHardGame Φ).rootPath_zero]
    rfl
  rw [nfceMatchesProfile_eq_true_iff]
  have hph : ∀ i : Fin (nfceHardGame Φ).numPlayers,
      (nfceHardGame Φ).playerHistory i.1 (nfceFLeaf Φ.numRounds Φ.terms.length z b k) =
        if i.1 = 0 then [(z, b.toNat)] else if i.1 = 1 then [(0, k)] else [] := by
    intro i
    simp only [EFG.playerHistory_eq]
    rw [hrp]
    simp only [List.filterMap_cons, List.filterMap_nil,
      nfceHardGame_getElem?_zero, nfceRootNode_eq, nfceHardGame_getElem?_A Φ hz,
      nfceHardGame_getElem?_C Φ hz b, nfceHardGame_getElem?_F Φ hz b]
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · by_cases hi1 : i.1 = 1
      · simp [hi1]
      · simp [hi0, hi1, Ne.symm hi0, Ne.symm hi1]
  have hA_iff : (s ⟨0, by simp [nfceHardGame_numPlayers]⟩ ⟨z, mem_infoSetsList_A Φ hz⟩).1 =
    b.toNat ↔
      profileAssign Φ s ⟨z, hz⟩ = b := by
    have hlt : (s ⟨0, by simp [nfceHardGame_numPlayers]⟩ ⟨z, mem_infoSetsList_A Φ hz⟩).1 < 2 :=
      lt_of_lt_of_eq (s ⟨0, by simp [nfceHardGame_numPlayers]⟩ ⟨z, mem_infoSetsList_A Φ hz⟩).2
        (nfce_arity_A hwf hz)
    simp only [profileAssign_apply]
    interval_cases (s ⟨0, by simp [nfceHardGame_numPlayers]⟩ ⟨z, mem_infoSetsList_A Φ hz⟩).1 <;>
      cases b <;> simp
  simp only [EFG.matchesNode_iff, EFG.matchesNodePlayer_iff, EFG.matchesHistory_iff]
  constructor
  · intro h
    have h0 := h ⟨0, by simp [nfceHardGame_numPlayers]⟩ (z, b.toNat)
      (by rw [hph]; simp) (mem_infoSetsList_A Φ hz)
    have h1 := h ⟨1, by simp [nfceHardGame_numPlayers]⟩ (0, k)
      (by rw [hph]; simp) (mem_infoSetsList_F hwf)
    exact ⟨hA_iff.mp h0, h1⟩
  · rintro ⟨hA, hF⟩ i p hp hI
    rw [hph] at hp
    split_ifs at hp with hi0 hi1
    · simp only [List.mem_singleton] at hp; subst hp
      have hiEq : i = ⟨0, by simp [nfceHardGame_numPlayers]⟩ := Fin.ext hi0
      subst hiEq
      exact hA_iff.mpr hA
    · simp only [List.mem_singleton] at hp; subst hp
      have hiEq : i = ⟨1, by simp [nfceHardGame_numPlayers]⟩ := Fin.ext hi1
      subst hiEq
      exact hF
    · cases hp

/-- Exact pure-profile match condition at a knowledge leaf `nfceKLeaf`. -/
theorem nfce_matches_KLeaf {Φ : PrenexDNF} (hwf : Φ.WellFormed)
    (s : (nfceHardGame Φ).PureProfile) {j z c : ℕ} (hj : j < Φ.numRounds)
    (hz : z < 2 * j + 1) (b : Bool) (hc : c < 2) :
    nfceMatchesProfile (nfceHardGame Φ) s (nfceKLeaf Φ.numRounds Φ.terms.length j z b c) = true ↔
      profileAssign Φ s ⟨z, by omega⟩ = b ∧
      (s ⟨j + 2, by simp [nfceHardGame]; omega⟩
        ⟨z, mem_infoSetsList_U Φ hj (by omega)⟩).1 = c := by
  have hz2n : z < 2 * Φ.numRounds := by omega
  have hrp : (nfceHardGame Φ).rootPath (nfceKLeaf Φ.numRounds Φ.terms.length j z b c) =
      [(0, z), (nfceANode z, b.toNat), (nfceCNode Φ.numRounds z b, j - z / 2 + 1),
       (nfceUNode Φ.numRounds j z b, c)] := by
    rw [(nfceHardGame Φ).rootPath_eq_of_parent (nfce_parent?_KLeaf hwf hj hz b hc),
      (nfceHardGame Φ).rootPath_eq_of_parent (nfce_parent?_U hwf hj (by omega) b),
      (nfceHardGame Φ).rootPath_eq_of_parent (nfce_parent?_C hwf hz2n b),
      (nfceHardGame Φ).rootPath_eq_of_parent (nfce_parent?_A hwf hz2n),
      (nfceHardGame Φ).rootPath_zero]
    rfl
  rw [nfceMatchesProfile_eq_true_iff]
  have hph : ∀ i : Fin (nfceHardGame Φ).numPlayers,
      (nfceHardGame Φ).playerHistory i.1 (nfceKLeaf Φ.numRounds Φ.terms.length j z b c) =
        if i.1 = 0 then [(z, b.toNat)] else if i.1 = j + 2 then [(z, c)] else [] := by
    intro i
    simp only [EFG.playerHistory_eq]
    rw [hrp]
    simp only [List.filterMap_cons, List.filterMap_nil,
      nfceHardGame_getElem?_zero, nfceRootNode_eq, nfceHardGame_getElem?_A Φ hz2n,
      nfceHardGame_getElem?_C Φ hz2n b, nfceHardGame_getElem?_U Φ hj (z := z) (by omega) b,
      show z ≠ 2 * j + 1 by omega, ↓reduceIte]
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · by_cases hiU : i.1 = j + 2
      · simp [hiU]
      · simp [hi0, hiU, Ne.symm hi0, Ne.symm hiU]
  have hA_iff : (s ⟨0, by simp [nfceHardGame_numPlayers]⟩ ⟨z, mem_infoSetsList_A Φ hz2n⟩).1 =
    b.toNat ↔
      profileAssign Φ s ⟨z, hz2n⟩ = b := by
    have hlt : (s ⟨0, by simp [nfceHardGame_numPlayers]⟩ ⟨z, mem_infoSetsList_A Φ hz2n⟩).1 < 2 :=
      lt_of_lt_of_eq (s ⟨0, by simp [nfceHardGame_numPlayers]⟩ ⟨z, mem_infoSetsList_A Φ hz2n⟩).2
        (nfce_arity_A hwf hz2n)
    simp only [profileAssign_apply]
    interval_cases (s ⟨0, by simp [nfceHardGame_numPlayers]⟩ ⟨z, mem_infoSetsList_A Φ hz2n⟩).1 <;>
      cases b <;> simp
  simp only [EFG.matchesNode_iff, EFG.matchesNodePlayer_iff, EFG.matchesHistory_iff]
  constructor
  · intro h
    have h0 := h ⟨0, by simp [nfceHardGame_numPlayers]⟩ (z, b.toNat)
      (by rw [hph]; simp) (mem_infoSetsList_A Φ hz2n)
    have hU := h ⟨j + 2, by simp [nfceHardGame_numPlayers]; omega⟩ (z, c)
      (by rw [hph]; simp) (mem_infoSetsList_U Φ hj (by omega))
    exact ⟨hA_iff.mp h0, hU⟩
  · rintro ⟨hA, hU⟩ i p hp hI
    rw [hph] at hp
    split_ifs at hp with hi0 hiU
    · simp only [List.mem_singleton] at hp; subst hp
      have hiEq : i = ⟨0, by simp [nfceHardGame_numPlayers]⟩ := Fin.ext hi0
      subst hiEq
      exact hA_iff.mpr hA
    · simp only [List.mem_singleton] at hp; subst hp
      have hiEq : i = ⟨j + 2, by simp [nfceHardGame_numPlayers]; omega⟩ := Fin.ext hiU
      subst hiEq
      exact hU
    · cases hp

/-- Exact pure-profile match condition at an uncertainty leaf `nfceUncLeaf`. -/
theorem nfce_matches_UncLeaf {Φ : PrenexDNF} (hwf : Φ.WellFormed)
    (s : (nfceHardGame Φ).PureProfile) {j c : ℕ} (hj : j < Φ.numRounds)
    (b : Bool) (hc : c < 3) :
    nfceMatchesProfile (nfceHardGame Φ) s (nfceUncLeaf Φ.numRounds Φ.terms.length j b c) = true ↔
      profileAssign Φ s ⟨2 * j + 1, by omega⟩ = b ∧
      (s ⟨j + 2, by simp [nfceHardGame]; omega⟩
        ⟨2 * j + 1, mem_infoSetsList_U Φ hj le_rfl⟩).1 = c := by
  have hz2n : 2 * j + 1 < 2 * Φ.numRounds := by omega
  have hrp : (nfceHardGame Φ).rootPath (nfceUncLeaf Φ.numRounds Φ.terms.length j b c) =
      [(0, 2 * j + 1), (nfceANode (2 * j + 1), b.toNat),
       (nfceCNode Φ.numRounds (2 * j + 1) b, 1),
       (nfceUNode Φ.numRounds j (2 * j + 1) b, c)] := by
    rw [(nfceHardGame Φ).rootPath_eq_of_parent (nfce_parent?_UncLeaf hwf hj b hc),
      (nfceHardGame Φ).rootPath_eq_of_parent (nfce_parent?_U hwf hj le_rfl b),
      (nfceHardGame Φ).rootPath_eq_of_parent (nfce_parent?_C hwf hz2n b),
      (nfceHardGame Φ).rootPath_eq_of_parent (nfce_parent?_A hwf hz2n),
      (nfceHardGame Φ).rootPath_zero, show j - (2 * j + 1) / 2 + 1 = 1 by omega]
    rfl
  rw [nfceMatchesProfile_eq_true_iff]
  have hph : ∀ i : Fin (nfceHardGame Φ).numPlayers,
      (nfceHardGame Φ).playerHistory i.1 (nfceUncLeaf Φ.numRounds Φ.terms.length j b c) =
        if i.1 = 0 then [(2 * j + 1, b.toNat)]
        else if i.1 = j + 2 then [(2 * j + 1, c)] else [] := by
    intro i
    simp only [EFG.playerHistory_eq]
    rw [hrp]
    simp only [List.filterMap_cons, List.filterMap_nil,
      nfceHardGame_getElem?_zero, nfceRootNode_eq, nfceHardGame_getElem?_A Φ hz2n,
      nfceHardGame_getElem?_C Φ hz2n b, nfceHardGame_getElem?_U Φ hj le_rfl b, ↓reduceIte]
    by_cases hi0 : i.1 = 0
    · simp [hi0]
    · by_cases hiU : i.1 = j + 2
      · simp [hiU]
      · simp [hi0, hiU, Ne.symm hi0, Ne.symm hiU]
  have hA_iff : (s ⟨0, by simp [nfceHardGame_numPlayers]⟩ ⟨2 * j +
    1, mem_infoSetsList_A Φ hz2n⟩).1 =
      b.toNat ↔ profileAssign Φ s ⟨2 * j + 1, hz2n⟩ = b := by
    have hlt : (s ⟨0, by simp [nfceHardGame_numPlayers]⟩ ⟨2 * j +
      1, mem_infoSetsList_A Φ hz2n⟩).1 < 2 :=
      lt_of_lt_of_eq (s ⟨0, by simp [nfceHardGame_numPlayers]⟩ ⟨2 * j +
        1, mem_infoSetsList_A Φ hz2n⟩).2
        (nfce_arity_A hwf hz2n)
    simp only [profileAssign_apply]
    interval_cases (s ⟨0, by simp [nfceHardGame_numPlayers]⟩ ⟨2 * j +
      1, mem_infoSetsList_A Φ hz2n⟩).1 <;>
      cases b <;> simp
  simp only [EFG.matchesNode_iff, EFG.matchesNodePlayer_iff, EFG.matchesHistory_iff]
  constructor
  · intro h
    have h0 := h ⟨0, by simp [nfceHardGame_numPlayers]⟩ (2 * j + 1, b.toNat)
      (by rw [hph]; simp) (mem_infoSetsList_A Φ hz2n)
    have hU := h ⟨j + 2, by simp [nfceHardGame_numPlayers]; omega⟩ (2 * j + 1, c)
      (by rw [hph]; simp) (mem_infoSetsList_U Φ hj le_rfl)
    exact ⟨hA_iff.mp h0, hU⟩
  · rintro ⟨hA, hU⟩ i p hp hI
    rw [hph] at hp
    split_ifs at hp with hi0 hiU
    · simp only [List.mem_singleton] at hp; subst hp
      have hiEq : i = ⟨0, by simp [nfceHardGame_numPlayers]⟩ := Fin.ext hi0
      subst hiEq
      exact hA_iff.mpr hA
    · simp only [List.mem_singleton] at hp; subst hp
      have hiEq : i = ⟨j + 2, by simp [nfceHardGame_numPlayers]; omega⟩ := Fin.ext hiU
      subst hiEq
      exact hU
    · cases hp

private theorem nfce_leafSW (Φ : PrenexDNF) (v : Fin (nfceHardGame Φ).nodes.length) :
    let sw := ∑ p : Fin (nfceHardGame Φ).numPlayers, ((nfceHardGame Φ).payoff v.1 p.1 : ℝ)
    (∀ z < 2 * Φ.numRounds, ∀ b : Bool, ∀ k (hk : k < Φ.terms.length),
      v.1 = nfceFLeaf Φ.numRounds Φ.terms.length z b k →
      sw = if litFalsifiesTerm z b (Φ.terms[k]'hk) then 0 else 3) ∧
    (∀ j < Φ.numRounds, ∀ z < 2 * j + 1, ∀ b : Bool, ∀ c < 2,
      v.1 = nfceKLeaf Φ.numRounds Φ.terms.length j z b c →
      sw = if b = decide (c = 1) then 3 else 0) ∧
    (∀ j < Φ.numRounds, ∀ b : Bool, ∀ c < 3,
      v.1 = nfceUncLeaf Φ.numRounds Φ.terms.length j b c →
      sw = match c with
        | 0 => if b = false then 2 else 0
        | 1 => if b = true then 2 else 0
        | _ => 3) := by
  dsimp only
  have hsum_pay : ∀ (ps : List ℚ), ps.length = Φ.numRounds + 2 →
      (nfceHardGame Φ).nodes[v.1]? = some (.leaf ps) →
      (∑ p : Fin (nfceHardGame Φ).numPlayers, ((nfceHardGame Φ).payoff v.1 p.1 : ℝ)) =
        (ps.sum : ℝ) := by
    intro ps hps hv
    have h1 : ∀ p : Fin (nfceHardGame Φ).numPlayers,
        ((nfceHardGame Φ).payoff v.1 p.1 : ℝ) = (ps.getD p.1 0 : ℝ) := by
      intro p; simp only [EFG.payoff_eq]; rw [hv]
    simp_rw [h1]
    have hcast : (∑ p : Fin (nfceHardGame Φ).numPlayers, (ps.getD p.1 0 : ℝ)) =
        ((∑ p : Fin (Φ.numRounds + 2), ps.getD p.1 0 : ℚ) : ℝ) := by
      rw [Rat.cast_sum]
      exact Finset.sum_congr rfl fun p _ => rfl
    rw [hcast]; congr 1
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem (by simp [hps])
    intro i hi₁ hi₂
    simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < ps.length by omega), Option.getD_some]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz b k hk hv
    have hget := nfceHardGame_getElem?_FLeaf Φ hz b hk
    rw [← hv] at hget
    split_ifs with hf
    · simp only [hf] at hget
      rw [hsum_pay _ (nfcePayZero_length Φ.numRounds) hget, nfcePayZero_sum]; norm_num
    · simp only [hf] at hget
      rw [hsum_pay _ (nfcePaySingle_length Φ.numRounds 1 3) hget,
        nfcePaySingle_sum Φ.numRounds 1 (by omega) 3]
      norm_num
  · intro j hj z hz b c hc hv
    have hget := nfceHardGame_getElem?_KLeaf Φ hj hz b hc
    rw [← hv] at hget
    split_ifs with hb
    · simp only [hb, ↓reduceIte] at hget
      rw [hsum_pay _ (nfcePaySingle_length Φ.numRounds 1 3) hget,
        nfcePaySingle_sum Φ.numRounds 1 (by omega) 3]
      norm_num
    · simp only [hb, ↓reduceIte] at hget
      rw [hsum_pay _ (nfcePayZero_length Φ.numRounds) hget, nfcePayZero_sum]; norm_num
  · intro j hj b c hc hv
    have hget := nfceHardGame_getElem?_UncLeaf Φ hj b hc
    rw [← hv] at hget
    interval_cases c
    · simp only at hget ⊢
      split_ifs with hb
      · simp only [hb] at hget
        rw [hsum_pay _ (nfcePaySingle_length Φ.numRounds (j + 2) 2) hget,
          nfcePaySingle_sum Φ.numRounds (j + 2) (by omega) 2]; norm_num
      · simp only [hb] at hget
        rw [hsum_pay _ (nfcePayZero_length Φ.numRounds) hget, nfcePayZero_sum]; norm_num
    · simp only at hget ⊢
      split_ifs with hb
      · simp only [hb] at hget
        rw [hsum_pay _ (nfcePaySingle_length Φ.numRounds (j + 2) 2) hget,
          nfcePaySingle_sum Φ.numRounds (j + 2) (by omega) 2]; norm_num
      · simp only [hb] at hget
        rw [hsum_pay _ (nfcePayZero_length Φ.numRounds) hget, nfcePayZero_sum]; norm_num
    · simp only at hget ⊢
      rw [hsum_pay _ (nfcePayCheck_length Φ.numRounds j) hget,
        nfcePayCheck_sum Φ.numRounds j hj]; norm_num

private theorem nfce_sum_chanceReach_pure_leaves {Φ : PrenexDNF} (hwf : Φ.WellFormed)
    (s : (nfceHardGame Φ).PureProfile) :
    (∑ v : Fin (nfceHardGame Φ).nodes.length,
      if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s v.1 then
        ((nfceHardGame Φ).chanceReach v.1 : ℝ) else 0) = 1 := by
  let k₀ := (s ⟨1, by simp [nfceHardGame_numPlayers]⟩ ⟨0, mem_infoSetsList_F hwf⟩).1
  have hk₀ : k₀ < Φ.terms.length :=
    lt_of_lt_of_eq (s ⟨1, by simp [nfceHardGame_numPlayers]⟩ ⟨0, mem_infoSetsList_F hwf⟩).2
      (nfce_arity_F hwf)
  let idxType := Σ z : Fin (2 * Φ.numRounds), Fin (Φ.numRounds - z.1 / 2 + 1)
  let nodeOf : idxType → Fin (nfceHardGame Φ).nodes.length := fun ⟨z, r⟩ =>
    let b := profileAssign Φ s z
    if hr : r.1 = 0 then
      ⟨nfceFLeaf Φ.numRounds Φ.terms.length z.1 b k₀,
        nfceHardGame_nodes_length Φ ▸ (nfceNode_bounds Φ).2.2.2.2.1 z.1 z.2 b k₀ hk₀⟩
    else
      let j := z.1 / 2 + (r.1 - 1)
      have hj : j < Φ.numRounds := by omega
      if hz : z.1 = 2 * j + 1 then
        let c := (s ⟨j + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨2 * j + 1, mem_infoSetsList_U Φ hj le_rfl⟩).1
        have hc : c < 3 :=
          lt_of_lt_of_eq (s ⟨j + 2, by simp [nfceHardGame_numPlayers]; omega⟩
            ⟨2 * j + 1, mem_infoSetsList_U Φ hj le_rfl⟩).2 (nfce_arity_U_unc hwf hj)
        ⟨nfceUncLeaf Φ.numRounds Φ.terms.length j b c,
          nfceHardGame_nodes_length Φ ▸ (nfceNode_bounds Φ).2.2.2.2.2.2 j hj b c hc⟩
      else
        let c := (s ⟨j + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨z.1, mem_infoSetsList_U Φ hj (by omega)⟩).1
        have hc : c < 2 :=
          lt_of_lt_of_eq (s ⟨j + 2, by simp [nfceHardGame_numPlayers]; omega⟩
            ⟨z.1, mem_infoSetsList_U Φ hj (by omega)⟩).2
            (nfce_arity_U_know hwf hj (z := z.1) (by omega))
        ⟨nfceKLeaf Φ.numRounds Φ.terms.length j z.1 b c,
          nfceHardGame_nodes_length Φ ▸
            (nfceNode_bounds Φ).2.2.2.2.2.1 j hj z.1 (by omega) b c hc⟩
  have hval_cr : ∀ x : idxType,
      ((nfceHardGame Φ).chanceReach (nodeOf x).1 : ℝ) =
        1 / ((2 * (Φ.numRounds : ℝ)) * (((Φ.numRounds - x.1.1 / 2 + 1 : ℕ) : ℝ))) := by
    rintro ⟨z, r⟩
    dsimp only [nodeOf]
    split_ifs with hr hz
    · rw [nfce_chanceReach_FLeaf hwf z.2 (profileAssign Φ s z) hk₀]; push_cast; ring
    · have hj : z.1 / 2 + (r.1 - 1) < Φ.numRounds := by omega
      have hdiv : z.1 / 2 = z.1 / 2 + (r.1 - 1) := by omega
      have hc : (s ⟨z.1 / 2 + (r.1 - 1) + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨2 * (z.1 / 2 + (r.1 - 1)) + 1, mem_infoSetsList_U Φ hj le_rfl⟩).1 < 3 :=
        lt_of_lt_of_eq (s ⟨z.1 / 2 + (r.1 - 1) + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨2 * (z.1 / 2 + (r.1 - 1)) + 1, mem_infoSetsList_U Φ hj le_rfl⟩).2
          (nfce_arity_U_unc hwf hj)
      rw [nfce_chanceReach_UncLeaf hwf hj (profileAssign Φ s z) hc]
      rw [← hdiv]; push_cast; ring
    · have hj : z.1 / 2 + (r.1 - 1) < Φ.numRounds := by omega
      have hc : (s ⟨z.1 / 2 + (r.1 - 1) + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨z.1, mem_infoSetsList_U Φ hj (by omega)⟩).1 < 2 :=
        lt_of_lt_of_eq (s ⟨z.1 / 2 + (r.1 - 1) + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨z.1, mem_infoSetsList_U Φ hj (by omega)⟩).2
          (nfce_arity_U_know hwf hj (z := z.1) (by omega))
      rw [nfce_chanceReach_KLeaf hwf hj (by omega) (profileAssign Φ s z) hc]; push_cast; ring
  have hval_ok : ∀ x : idxType,
      (nfceHardGame Φ).isLeaf (nodeOf x).1 = true ∧
      nfceMatchesProfile (nfceHardGame Φ) s (nodeOf x).1 = true := by
    rintro ⟨z, r⟩
    dsimp only [nodeOf]
    split_ifs with hr hz
    · refine ⟨by simp only [EFG.isLeaf_eq]; rw [nfceHardGame_getElem?_FLeaf Φ z.2 _ hk₀],
        (nfce_matches_FLeaf hwf s z.2 _ hk₀).mpr ⟨rfl, rfl⟩⟩
    · have hj : z.1 / 2 + (r.1 - 1) < Φ.numRounds := by omega
      have hc : (s ⟨z.1 / 2 + (r.1 - 1) + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨2 * (z.1 / 2 + (r.1 - 1)) + 1, mem_infoSetsList_U Φ hj le_rfl⟩).1 < 3 :=
        lt_of_lt_of_eq (s ⟨z.1 / 2 + (r.1 - 1) + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨2 * (z.1 / 2 + (r.1 - 1)) + 1, mem_infoSetsList_U Φ hj le_rfl⟩).2
          (nfce_arity_U_unc hwf hj)
      refine ⟨by simp only [EFG.isLeaf_eq]; rw [nfceHardGame_getElem?_UncLeaf Φ hj _ hc],
        (nfce_matches_UncLeaf hwf s hj _ hc).mpr ⟨?_, rfl⟩⟩
      congr 1; exact Fin.ext hz.symm
    · have hj : z.1 / 2 + (r.1 - 1) < Φ.numRounds := by omega
      have hc : (s ⟨z.1 / 2 + (r.1 - 1) + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨z.1, mem_infoSetsList_U Φ hj (by omega)⟩).1 < 2 :=
        lt_of_lt_of_eq (s ⟨z.1 / 2 + (r.1 - 1) + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨z.1, mem_infoSetsList_U Φ hj (by omega)⟩).2
          (nfce_arity_U_know hwf hj (z := z.1) (by omega))
      refine ⟨by simp only [EFG.isLeaf_eq]; rw [nfceHardGame_getElem?_KLeaf Φ hj (by omega) _ hc],
        (nfce_matches_KLeaf hwf s hj (by omega) _ hc).mpr ⟨rfl, rfl⟩⟩
  have hinj : Function.Injective nodeOf := by
    rintro ⟨z₁, r₁⟩ ⟨z₂, r₂⟩ heq
    have hval := congrArg Fin.val heq
    dsimp only [nodeOf] at hval
    have hFL_lt : ∀ z < 2 * Φ.numRounds, ∀ b k, k < Φ.terms.length →
        nfceFLeaf Φ.numRounds Φ.terms.length z b k <
          nfceULeafBase Φ.numRounds Φ.terms.length := by
      intro z hz b k hk; simp only [nfceFLeaf_eq, nfceULeafBase_eq]
      have h1 : (2 * z + b.toNat) + 1 ≤ 4 * Φ.numRounds := by
        cases b <;> dsimp [Bool.toNat] <;> omega
      have h2 : (2 * z + b.toNat) * Φ.terms.length + Φ.terms.length ≤
          4 * Φ.numRounds * Φ.terms.length := by nlinarith
      omega
    have hKL_rng : ∀ j < Φ.numRounds, ∀ z < 2 * j + 1, ∀ b c, c < 2 →
        nfceULeafBase Φ.numRounds Φ.terms.length + (4 * j * j + 6 * j) ≤
          nfceKLeaf Φ.numRounds Φ.terms.length j z b c ∧
        nfceKLeaf Φ.numRounds Φ.terms.length j z b c <
          nfceULeafBase Φ.numRounds Φ.terms.length + (4 * j * j + 6 * j) + (4 * j + 2) * 2 := by
      intro j hj z hz b c hc; simp only [nfceKLeaf_eq]
      cases b <;> dsimp [Bool.toNat] <;> omega
    have hUL_rng : ∀ j < Φ.numRounds, ∀ b c, c < 3 →
        nfceULeafBase Φ.numRounds Φ.terms.length + (4 * j * j + 6 * j) + (4 * j + 2) * 2 ≤
          nfceUncLeaf Φ.numRounds Φ.terms.length j b c ∧
        nfceUncLeaf Φ.numRounds Φ.terms.length j b c <
          nfceULeafBase Φ.numRounds Φ.terms.length + (4 * (j + 1) * (j + 1) + 6 * (j + 1)) := by
      intro j hj b c hc; simp only [nfceUncLeaf_eq]
      have : 4 * (j + 1) * (j + 1) + 6 * (j + 1) =
          (4 * j * j + 6 * j) + (4 * j + 2) * 2 + 6 := by ring
      cases b <;> dsimp [Bool.toNat] <;> omega
    have hmono : ∀ a b : ℕ, a < b → 4 * (a + 1) * (a + 1) + 6 * (a + 1) ≤ 4 * b * b + 6 * b := by
      intro a b hab; have : a + 1 ≤ b := hab; nlinarith
    have hmonoKL : ∀ a b : ℕ, a < b →
        (4 * a * a + 6 * a) + (4 * a + 2) * 2 ≤ 4 * b * b + 6 * b := by
      intro a b hab; have : a + 1 ≤ b := hab; nlinarith
    split_ifs at hval with hr1 hr2 hz2 hz1 hr2' hz2' hz1' hr2''
    · dsimp only at hval
      simp only [nfceFLeaf_eq] at hval
      have hmpos : 0 < Φ.terms.length := List.length_pos_of_ne_nil hwf.2.1
      have hidx := Nat.eq_of_mul_eq_mul_right hmpos (by omega :
        (2 * z₁.1 + (profileAssign Φ s z₁).toNat) * Φ.terms.length =
          (2 * z₂.1 + (profileAssign Φ s z₂).toNat) * Φ.terms.length)
      have hzEq : z₁ = z₂ := Fin.ext (by
        cases h1 : profileAssign Φ s z₁ <;> cases h2 : profileAssign Φ s z₂ <;>
          simp [h1, h2] at hidx <;> omega)
      subst hzEq; exact Sigma.ext rfl (heq_of_eq (Fin.ext (hr1.trans hr2.symm)))
    · have := hFL_lt z₁.1 z₁.2 (profileAssign Φ s z₁) k₀ hk₀
      dsimp only at hval; simp only [nfceUncLeaf_eq] at hval; omega
    · have := hFL_lt z₁.1 z₁.2 (profileAssign Φ s z₁) k₀ hk₀
      dsimp only at hval; simp only [nfceKLeaf_eq] at hval; omega
    · have := hFL_lt z₂.1 z₂.2 (profileAssign Φ s z₂) k₀ hk₀
      dsimp only at hval; simp only [nfceUncLeaf_eq] at hval; omega
    · dsimp only at hval
      let j₁ := z₁.1 / 2 + (r₁.1 - 1)
      let j₂ := z₂.1 / 2 + (r₂.1 - 1)
      change nfceUncLeaf Φ.numRounds Φ.terms.length j₁ (profileAssign Φ s z₁)
          (s ⟨j₁ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
            ⟨2 * j₁ + 1, mem_infoSetsList_U Φ (by omega) le_rfl⟩).1 =
        nfceUncLeaf Φ.numRounds Φ.terms.length j₂ (profileAssign Φ s z₂)
          (s ⟨j₂ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
            ⟨2 * j₂ + 1, mem_infoSetsList_U Φ (by omega) le_rfl⟩).1 at hval
      have h1 := hUL_rng j₁ (by omega) (profileAssign Φ s z₁) _ (lt_of_lt_of_eq
        (s ⟨j₁ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨2 * j₁ + 1, mem_infoSetsList_U Φ (by omega) le_rfl⟩).2 (nfce_arity_U_unc hwf (by omega)))
      have h2 := hUL_rng j₂ (by omega) (profileAssign Φ s z₂) _ (lt_of_lt_of_eq
        (s ⟨j₂ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨2 * j₂ + 1, mem_infoSetsList_U Φ (by omega) le_rfl⟩).2 (nfce_arity_U_unc hwf (by omega)))
      have hjEq : j₁ = j₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hmono j₁ j₂ hlt; omega
        · have := hmono j₂ j₁ hgt; omega
      have hzEq : z₁ = z₂ := Fin.ext (by omega)
      subst hzEq
      have hrEq : r₁ = r₂ := Fin.ext (by dsimp only [j₁, j₂] at hjEq; omega)
      exact Sigma.ext rfl (heq_of_eq hrEq)
    · dsimp only at hval
      let j₁ := z₁.1 / 2 + (r₁.1 - 1)
      let j₂ := z₂.1 / 2 + (r₂.1 - 1)
      change nfceUncLeaf Φ.numRounds Φ.terms.length j₁ (profileAssign Φ s z₁)
          (s ⟨j₁ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
            ⟨2 * j₁ + 1, mem_infoSetsList_U Φ (by omega) le_rfl⟩).1 =
        nfceKLeaf Φ.numRounds Φ.terms.length j₂ z₂.1 (profileAssign Φ s z₂)
          (s ⟨j₂ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
            ⟨z₂.1, mem_infoSetsList_U Φ (by omega) (by omega)⟩).1 at hval
      have h1 := hUL_rng j₁ (by omega) (profileAssign Φ s z₁) _ (lt_of_lt_of_eq
        (s ⟨j₁ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨2 * j₁ + 1, mem_infoSetsList_U Φ (by omega) le_rfl⟩).2 (nfce_arity_U_unc hwf (by omega)))
      have h2 := hKL_rng j₂ (by omega) z₂.1 (by omega) (profileAssign Φ s z₂) _ (lt_of_lt_of_eq
        (s ⟨j₂ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨z₂.1, mem_infoSetsList_U Φ (by omega) (by omega)⟩).2
        (nfce_arity_U_know hwf (by omega) (z := z₂.1) (by omega)))
      exfalso
      rcases lt_trichotomy j₁ j₂ with hlt | heqj | hgt
      · have := hmono j₁ j₂ hlt; omega
      · have hquad : 4 * j₁ * j₁ + 6 * j₁ = 4 * j₂ * j₂ + 6 * j₂ := by rw [heqj]
        omega
      · have := hmonoKL j₂ j₁ hgt; omega
    · have := hFL_lt z₂.1 z₂.2 (profileAssign Φ s z₂) k₀ hk₀
      dsimp only at hval; simp only [nfceKLeaf_eq] at hval; omega
    · dsimp only at hval
      let j₁ := z₁.1 / 2 + (r₁.1 - 1)
      let j₂ := z₂.1 / 2 + (r₂.1 - 1)
      change nfceKLeaf Φ.numRounds Φ.terms.length j₁ z₁.1 (profileAssign Φ s z₁)
          (s ⟨j₁ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
            ⟨z₁.1, mem_infoSetsList_U Φ (by omega) (by omega)⟩).1 =
        nfceUncLeaf Φ.numRounds Φ.terms.length j₂ (profileAssign Φ s z₂)
          (s ⟨j₂ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
            ⟨2 * j₂ + 1, mem_infoSetsList_U Φ (by omega) le_rfl⟩).1 at hval
      have h1 := hKL_rng j₁ (by omega) z₁.1 (by omega) (profileAssign Φ s z₁) _ (lt_of_lt_of_eq
        (s ⟨j₁ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨z₁.1, mem_infoSetsList_U Φ (by omega) (by omega)⟩).2
        (nfce_arity_U_know hwf (by omega) (z := z₁.1) (by omega)))
      have h2 := hUL_rng j₂ (by omega) (profileAssign Φ s z₂) _ (lt_of_lt_of_eq
        (s ⟨j₂ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨2 * j₂ + 1, mem_infoSetsList_U Φ (by omega) le_rfl⟩).2 (nfce_arity_U_unc hwf (by omega)))
      exfalso
      rcases lt_trichotomy j₁ j₂ with hlt | heqj | hgt
      · have := hmonoKL j₁ j₂ hlt; omega
      · have hquad : 4 * j₁ * j₁ + 6 * j₁ = 4 * j₂ * j₂ + 6 * j₂ := by rw [heqj]
        omega
      · have := hmono j₂ j₁ hgt; omega
    · dsimp only at hval
      let j₁ := z₁.1 / 2 + (r₁.1 - 1)
      let j₂ := z₂.1 / 2 + (r₂.1 - 1)
      change nfceKLeaf Φ.numRounds Φ.terms.length j₁ z₁.1 (profileAssign Φ s z₁)
          (s ⟨j₁ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
            ⟨z₁.1, mem_infoSetsList_U Φ (by omega) (by omega)⟩).1 =
        nfceKLeaf Φ.numRounds Φ.terms.length j₂ z₂.1 (profileAssign Φ s z₂)
          (s ⟨j₂ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
            ⟨z₂.1, mem_infoSetsList_U Φ (by omega) (by omega)⟩).1 at hval
      have h1 := hKL_rng j₁ (by omega) z₁.1 (by omega) (profileAssign Φ s z₁) _ (lt_of_lt_of_eq
        (s ⟨j₁ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨z₁.1, mem_infoSetsList_U Φ (by omega) (by omega)⟩).2
        (nfce_arity_U_know hwf (by omega) (z := z₁.1) (by omega)))
      have h2 := hKL_rng j₂ (by omega) z₂.1 (by omega) (profileAssign Φ s z₂) _ (lt_of_lt_of_eq
        (s ⟨j₂ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨z₂.1, mem_infoSetsList_U Φ (by omega) (by omega)⟩).2
        (nfce_arity_U_know hwf (by omega) (z := z₂.1) (by omega)))
      have hjEq : j₁ = j₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hmonoKL j₁ j₂ hlt; omega
        · have := hmonoKL j₂ j₁ hgt; omega
      simp only [nfceKLeaf_eq] at hval
      have hc1 : (s ⟨j₁ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨z₁.1, mem_infoSetsList_U Φ (by omega) (by omega)⟩).1 < 2 :=
        lt_of_lt_of_eq (s ⟨j₁ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨z₁.1, mem_infoSetsList_U Φ (by omega) (by omega)⟩).2
          (nfce_arity_U_know hwf (by omega) (z := z₁.1) (by omega))
      have hc2 : (s ⟨j₂ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨z₂.1, mem_infoSetsList_U Φ (by omega) (by omega)⟩).1 < 2 :=
        lt_of_lt_of_eq (s ⟨j₂ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
          ⟨z₂.1, mem_infoSetsList_U Φ (by omega) (by omega)⟩).2
          (nfce_arity_U_know hwf (by omega) (z := z₂.1) (by omega))
      have hval' : (2 * z₁.1 + (profileAssign Φ s z₁).toNat) * 2 +
          (s ⟨j₁ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
            ⟨z₁.1, mem_infoSetsList_U Φ (by omega) (by omega)⟩).1 =
          (2 * z₂.1 + (profileAssign Φ s z₂).toNat) * 2 +
          (s ⟨j₂ + 2, by simp [nfceHardGame_numPlayers]; omega⟩
            ⟨z₂.1, mem_infoSetsList_U Φ (by omega) (by omega)⟩).1 := by
        have hquad : 4 * j₁ * j₁ + 6 * j₁ = 4 * j₂ * j₂ + 6 * j₂ := by rw [hjEq]
        omega
      have hzEq : z₁ = z₂ := Fin.ext (by
        cases h1 : profileAssign Φ s z₁ <;> cases h2 : profileAssign Φ s z₂ <;>
          simp [h1, h2] at hval' <;> omega)
      subst hzEq
      have hrEq : r₁ = r₂ := Fin.ext (by dsimp only [j₁, j₂] at hjEq; omega)
      exact Sigma.ext rfl (heq_of_eq hrEq)
  let emb : idxType ↪ Fin (nfceHardGame Φ).nodes.length := ⟨nodeOf, hinj⟩
  let f : Fin (nfceHardGame Φ).nodes.length → ℝ := fun v =>
    if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s v.1 then
      ((nfceHardGame Φ).chanceReach v.1 : ℝ) else 0
  have hsub : (∑ v : Fin (nfceHardGame Φ).nodes.length, f v) =
      ∑ v ∈ Finset.univ.map emb, f v := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv_not
    have hfalse : ((nfceHardGame Φ).isLeaf v.1 &&
        nfceMatchesProfile (nfceHardGame Φ) s v.1) = false := by
      by_contra htrue
      simp only [Bool.not_eq_false, Bool.and_eq_true] at htrue
      rcases htrue with ⟨hleaf, hmatch⟩
      rcases nfceHardGame_node_cases Φ v with h0 | ⟨z, hz, hv_eq⟩ |
          ⟨z, hz, b, hv_eq⟩ | ⟨z, hz, b, hv_eq⟩ | ⟨j, hj, z, hz, b, hv_eq⟩ |
          ⟨z, hz, b, k, hk, hv_eq⟩ | ⟨j, hj, z, hz, b, c, hc, hv_eq⟩ |
          ⟨j, hj, b, c, hc, hv_eq⟩
      · simp [EFG.isLeaf_eq, h0, nfceHardGame_getElem?_zero, nfceRootNode_eq] at hleaf
      · simp [EFG.isLeaf_eq, hv_eq, nfceHardGame_getElem?_A Φ hz] at hleaf
      · simp [EFG.isLeaf_eq, hv_eq, nfceHardGame_getElem?_C Φ hz b] at hleaf
      · simp [EFG.isLeaf_eq, hv_eq, nfceHardGame_getElem?_F Φ hz b] at hleaf
      · simp [EFG.isLeaf_eq, hv_eq, nfceHardGame_getElem?_U Φ hj hz b] at hleaf
        split_ifs at hleaf
      · rw [hv_eq, nfce_matches_FLeaf hwf s hz b hk] at hmatch
        apply hv_not; rw [Finset.mem_map]
        refine ⟨⟨⟨z, hz⟩, ⟨0, by omega⟩⟩, Finset.mem_univ _, Fin.ext ?_⟩
        change (nodeOf ⟨⟨z, hz⟩, ⟨0, by omega⟩⟩).1 = v.1
        dsimp only [nodeOf]; simp [hv_eq, hmatch.1, hmatch.2, k₀]
      · rw [hv_eq, nfce_matches_KLeaf hwf s hj hz b hc] at hmatch
        apply hv_not; rw [Finset.mem_map]
        have hr_lt : j - z / 2 + 1 < Φ.numRounds - z / 2 + 1 := by omega
        refine ⟨⟨⟨z, by omega⟩, ⟨j - z / 2 + 1, hr_lt⟩⟩, Finset.mem_univ _, Fin.ext ?_⟩
        change (nodeOf ⟨⟨z, by omega⟩, ⟨j - z / 2 + 1, hr_lt⟩⟩).1 = v.1
        dsimp only [nodeOf]
        have hj' : z / 2 + (j - z / 2 + 1 - 1) = j := by omega
        have hne0 : j - z / 2 + 1 ≠ 0 := by omega
        have hnez : z ≠ 2 * j + 1 := by omega
        simp only [hne0, ↓reduceDIte, hj', hnez, hv_eq, hmatch.1]
        congr 1
        refine Eq.trans ?_ hmatch.2
        exact nfce_profile_val_congr s (by dsimp; omega) rfl
      · rw [hv_eq, nfce_matches_UncLeaf hwf s hj b hc] at hmatch
        apply hv_not; rw [Finset.mem_map]
        have hr_lt : 1 < Φ.numRounds - (2 * j + 1) / 2 + 1 := by omega
        refine ⟨⟨⟨2 * j + 1, by omega⟩, ⟨1, hr_lt⟩⟩, Finset.mem_univ _, Fin.ext ?_⟩
        change (nodeOf ⟨⟨2 * j + 1, by omega⟩, ⟨1, hr_lt⟩⟩).1 = v.1
        dsimp only [nodeOf]
        have hj' : (2 * j + 1) / 2 + (1 - 1) = j := by omega
        simp only [Nat.one_ne_zero, ↓reduceDIte, hj', hv_eq, hmatch.1]
        congr 1
        refine Eq.trans ?_ hmatch.2
        exact nfce_profile_val_congr s (by dsimp; omega) (by dsimp; omega)
    simp only [f, hfalse, Bool.false_eq_true, ↓reduceIte]
  change (∑ v : Fin (nfceHardGame Φ).nodes.length, f v) = 1
  rw [hsub, Finset.sum_map]
  have hterm : ∀ x : idxType, f (emb x) =
      1 / ((2 * (Φ.numRounds : ℝ)) * (((Φ.numRounds - x.1.1 / 2 + 1 : ℕ) : ℝ))) := fun x => by
    have ⟨hl, hm⟩ := hval_ok x
    change (if (nfceHardGame Φ).isLeaf (nodeOf x).1 &&
        nfceMatchesProfile (nfceHardGame Φ) s (nodeOf x).1 then
      ((nfceHardGame Φ).chanceReach (nodeOf x).1 : ℝ) else 0) = _
    simp only [hl, hm, Bool.and_self, ↓reduceIte]
    exact hval_cr x
  simp_rw [hterm]
  rw [Fintype.sum_sigma]
  have hinner : ∀ z : Fin (2 * Φ.numRounds),
      (∑ _r : Fin (Φ.numRounds - z.1 / 2 + 1),
        (1 : ℝ) / ((2 * (Φ.numRounds : ℝ)) * (((Φ.numRounds - z.1 / 2 + 1 : ℕ) : ℝ)))) =
      1 / (2 * (Φ.numRounds : ℝ)) := by
    intro z
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos1 : (2 * (Φ.numRounds : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < (Φ.numRounds : ℝ) := by exact_mod_cast hwf.1
      positivity
    have hpos2 : (((Φ.numRounds - z.1 / 2 + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (Φ.numRounds : ℝ) := by exact_mod_cast hwf.1
  push_cast
  field_simp

private theorem nfce_pureSocialWelfare_eq {Φ : PrenexDNF}
    (s : (nfceHardGame Φ).PureProfile) :
    (nfceHardInstance Φ).objValue ((nfceHardGame Φ).purePlan s) =
      ∑ v : Fin (nfceHardGame Φ).nodes.length,
        if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s v.1 then
          ((nfceHardGame Φ).chanceReach v.1 : ℝ) *
            (∑ p : Fin (nfceHardGame Φ).numPlayers, ((nfceHardGame Φ).payoff v.1 p.1 : ℝ))
        else 0 := by
  simp only [EFGInstance.objValue_eq, nfceHardInstance_eq]
  have h1 : ∀ p : Fin (nfceHardGame Φ).numPlayers,
      (((List.replicate (Φ.numRounds + 2) (1 : ℚ)).getD p.1 0 : ℚ) : ℝ) = 1 := by
    intro p
    have hp : p.1 < Φ.numRounds + 2 := p.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hp]),
      Option.getD_some, List.getElem_replicate]
    norm_num
  simp_rw [h1, one_mul, nfceExpPayoff_purePlan_eq_purePayoff]
  unfold nfcePurePayoff
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hcond : (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s v.1
  · simp only [hcond, ↓reduceIte, Finset.mul_sum]
  · simp [hcond]

/-! ### `prop:invalidprofile` and `cor:value1plan` -/

/-- **Lemma (`prop:invalidprofile`)**: For any pure strategy profile `s` of `G_Φ`:
* if `s` is a good strategy profile, its social welfare is `3`;
* otherwise, its social welfare is at most `3 - 1 / (2 * n * (n + 1))`. -/
theorem prop_invalidprofile {Φ : PrenexDNF} (hwf : Φ.WellFormed)
    (s : (nfceHardGame Φ).PureProfile) :
    (GoodProfile hwf s → (nfceHardInstance Φ).objValue ((nfceHardGame Φ).purePlan s) = 3) ∧
    (¬ GoodProfile hwf s →
      (nfceHardInstance Φ).objValue ((nfceHardGame Φ).purePlan s) ≤
        3 - 1 / (2 * (Φ.numRounds : ℝ) * ((Φ.numRounds : ℝ) + 1))) := by
  have hsum1 : (∑ v : Fin (nfceHardGame Φ).nodes.length,
      if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s v.1 then
        ((nfceHardGame Φ).chanceReach v.1 : ℝ) else 0) = 1 :=
    nfce_sum_chanceReach_pure_leaves hwf s
  have hsw_le3 : ∀ v : Fin (nfceHardGame Φ).nodes.length, (nfceHardGame Φ).isLeaf v.1 = true →
      (∑ p : Fin (nfceHardGame Φ).numPlayers, ((nfceHardGame Φ).payoff v.1 p.1 : ℝ)) ≤ 3 := by
    intro v hv
    have hL := nfce_leafSW Φ v
    rcases nfceHardGame_node_cases Φ v with h0 | ⟨z, hz, hv_eq⟩ |
        ⟨z, hz, b, hv_eq⟩ | ⟨z, hz, b, hv_eq⟩ | ⟨j, hj, z, hz, b, hv_eq⟩ |
        ⟨z, hz, b, k, hk, hv_eq⟩ | ⟨j, hj, z, hz, b, c, hc, hv_eq⟩ |
        ⟨j, hj, b, c, hc, hv_eq⟩
    · simp [EFG.isLeaf_eq, h0, nfceHardGame_getElem?_zero, nfceRootNode_eq] at hv
    · simp [EFG.isLeaf_eq, hv_eq, nfceHardGame_getElem?_A Φ hz] at hv
    · simp [EFG.isLeaf_eq, hv_eq, nfceHardGame_getElem?_C Φ hz b] at hv
    · simp [EFG.isLeaf_eq, hv_eq, nfceHardGame_getElem?_F Φ hz b] at hv
    · simp [EFG.isLeaf_eq, hv_eq, nfceHardGame_getElem?_U Φ hj hz b] at hv
      split_ifs at hv
    · rw [hL.1 z hz b k hk hv_eq]; split_ifs <;> norm_num
    · rw [hL.2.1 j hj z hz b c hc hv_eq]; split_ifs <;> norm_num
    · rw [hL.2.2 j hj b c hc hv_eq]
      interval_cases c
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num
      · norm_num
  have hnonneg : ∀ v : Fin (nfceHardGame Φ).nodes.length,
      0 ≤ ((nfceHardGame Φ).chanceReach v.1 : ℝ) := by
    intro v
    have hpos : (0 : ℚ) ≤ (nfceHardGame Φ).chanceReach v.1 :=
      le_trans (by positivity) (r_allreachable hwf v)
    exact_mod_cast hpos
  constructor
  · rintro ⟨k, hk, hF, hsat, hUunc, hUknow⟩
    rw [nfce_pureSocialWelfare_eq s]
    have hall3 : ∀ v : Fin (nfceHardGame Φ).nodes.length,
        (if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s v.1 then
          ((nfceHardGame Φ).chanceReach v.1 : ℝ) *
            (∑ p : Fin (nfceHardGame Φ).numPlayers, ((nfceHardGame Φ).payoff v.1 p.1 : ℝ))
          else 0) =
        (if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s v.1 then
          ((nfceHardGame Φ).chanceReach v.1 : ℝ) * 3 else 0) := by
      intro v
      split_ifs with hcond
      · congr 1
        rw [Bool.and_eq_true] at hcond
        rcases hcond with ⟨hleaf, hmatch⟩
        have hL := nfce_leafSW Φ v
        rcases nfceHardGame_node_cases Φ v with h0 | ⟨z, hz, hv_eq⟩ |
            ⟨z, hz, b, hv_eq⟩ | ⟨z, hz, b, hv_eq⟩ | ⟨j, hj, z, hz, b, hv_eq⟩ |
            ⟨z, hz, b, k', hk', hv_eq⟩ | ⟨j, hj, z, hz, b, c, hc, hv_eq⟩ |
            ⟨j, hj, b, c, hc, hv_eq⟩
        · simp [EFG.isLeaf_eq, h0, nfceHardGame_getElem?_zero, nfceRootNode_eq] at hleaf
        · simp [EFG.isLeaf_eq, hv_eq, nfceHardGame_getElem?_A Φ hz] at hleaf
        · simp [EFG.isLeaf_eq, hv_eq, nfceHardGame_getElem?_C Φ hz b] at hleaf
        · simp [EFG.isLeaf_eq, hv_eq, nfceHardGame_getElem?_F Φ hz b] at hleaf
        · simp [EFG.isLeaf_eq, hv_eq, nfceHardGame_getElem?_U Φ hj hz b] at hleaf
          split_ifs at hleaf
        · rw [hv_eq, nfce_matches_FLeaf hwf s hz b hk'] at hmatch
          rw [hL.1 z hz b k' hk' hv_eq]
          have hkEq : k' = k := hmatch.2.symm.trans hF
          subst hkEq
          have hnf : litFalsifiesTerm z b Φ.terms[k'] = false := by
            simp only [litFalsifiesTerm_eq]
            rw [List.any_eq_false]
            intro l hl
            simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
            intro hlv hlb
            have hsatl := hsat l hl
            rw [hlv] at hsatl
            simp only [extendAssign_apply, hz, ↓reduceDIte] at hsatl
            rw [hmatch.1, hlb] at hsatl
            cases b <;> cases hsatl
          simp [hnf]
        · rw [hv_eq, nfce_matches_KLeaf hwf s hj hz b hc] at hmatch
          rw [hL.2.1 j hj z hz b c hc hv_eq]
          have hck := hmatch.2.symm.trans (hUknow ⟨j, hj⟩ z hz)
          rw [hmatch.1] at hck
          have hbeq : b = decide (c = 1) := by
            cases b <;> simp [Bool.toNat] at hck <;> simp [hck]
          simp [hbeq]
        · rw [hv_eq, nfce_matches_UncLeaf hwf s hj b hc] at hmatch
          rw [hL.2.2 j hj b c hc hv_eq]
          have hc2 : c = 2 := hmatch.2.symm.trans (hUunc ⟨j, hj⟩)
          subst hc2; rfl
      · rfl
    simp_rw [hall3]
    have hfac : (∑ v : Fin (nfceHardGame Φ).nodes.length,
        if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s v.1 then
          ((nfceHardGame Φ).chanceReach v.1 : ℝ) * 3 else 0) =
        (∑ v : Fin (nfceHardGame Φ).nodes.length,
          if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s v.1 then
            ((nfceHardGame Φ).chanceReach v.1 : ℝ) else 0) * 3 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [hfac, hsum1]; ring
  · intro hnotGood
    have hbad : ∃ v₀ : Fin (nfceHardGame Φ).nodes.length,
        (nfceHardGame Φ).isLeaf v₀.1 = true ∧
        nfceMatchesProfile (nfceHardGame Φ) s v₀.1 = true ∧
        (∑ p : Fin (nfceHardGame Φ).numPlayers, ((nfceHardGame Φ).payoff v₀.1 p.1 : ℝ)) ≤ 2 := by
      by_contra hall
      push Not at hall
      apply hnotGood
      let k := (s ⟨1, by simp [nfceHardGame_numPlayers]⟩ ⟨0, mem_infoSetsList_F hwf⟩).1
      have hk : k < Φ.terms.length :=
        lt_of_lt_of_eq (s ⟨1, by simp [nfceHardGame_numPlayers]⟩ ⟨0, mem_infoSetsList_F hwf⟩).2
          (nfce_arity_F hwf)
      refine ⟨k, hk, rfl, ?_, ?_, ?_⟩
      · intro l hl
        have hlz : l.1 < 2 * Φ.numRounds := hwf.2.2 Φ.terms[k] (List.getElem_mem hk) l hl
        let b := profileAssign Φ s ⟨l.1, hlz⟩
        let v₀ : Fin (nfceHardGame Φ).nodes.length :=
          ⟨nfceFLeaf Φ.numRounds Φ.terms.length l.1 b k, nfceHardGame_nodes_length Φ ▸
            (nfceNode_bounds Φ).2.2.2.2.1 l.1 hlz b k hk⟩
        have hleaf : (nfceHardGame Φ).isLeaf v₀.1 = true := by
          simp [EFG.isLeaf_eq, v₀, nfceHardGame_getElem?_FLeaf Φ hlz b hk]
        have hmatch : nfceMatchesProfile (nfceHardGame Φ) s v₀.1 = true :=
          (nfce_matches_FLeaf hwf s hlz b hk).mpr ⟨rfl, rfl⟩
        have hgt2 := hall v₀ hleaf hmatch
        rw [(nfce_leafSW Φ v₀).1 l.1 hlz b k hk rfl] at hgt2
        have hnf : litFalsifiesTerm l.1 b Φ.terms[k] = false := by
          cases hf : litFalsifiesTerm l.1 b Φ.terms[k]
          · rfl
          · rw [hf] at hgt2; norm_num at hgt2
        simp only [extendAssign_apply, hlz, ↓reduceDIte]
        by_contra hne
        have htrue : litFalsifiesTerm l.1 b Φ.terms[k] = true := by
          simp only [litFalsifiesTerm_eq]
          rw [List.any_eq_true]
          refine ⟨l, hl, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, true_and]
          change b ≠ l.2 at hne
          cases h1 : b <;> cases h2 : l.2 <;> simp_all
        rw [htrue] at hnf; cases hnf
      · intro j
        let b := profileAssign Φ s ⟨2 * j.1 + 1, by omega⟩
        let c := (s ⟨j.1 + 2, by simp [nfceHardGame_numPlayers]⟩
          ⟨2 * j.1 + 1, mem_infoSetsList_U Φ j.2 le_rfl⟩).1
        have hc : c < 3 :=
          lt_of_lt_of_eq (s ⟨j.1 + 2, by simp [nfceHardGame_numPlayers]⟩
            ⟨2 * j.1 + 1, mem_infoSetsList_U Φ j.2 le_rfl⟩).2 (nfce_arity_U_unc hwf j.2)
        let v₀ : Fin (nfceHardGame Φ).nodes.length :=
          ⟨nfceUncLeaf Φ.numRounds Φ.terms.length j.1 b c, nfceHardGame_nodes_length Φ ▸
            (nfceNode_bounds Φ).2.2.2.2.2.2 j.1 j.2 b c hc⟩
        have hleaf : (nfceHardGame Φ).isLeaf v₀.1 = true := by
          simp [EFG.isLeaf_eq, v₀, nfceHardGame_getElem?_UncLeaf Φ j.2 b hc]
        have hmatch : nfceMatchesProfile (nfceHardGame Φ) s v₀.1 = true :=
          (nfce_matches_UncLeaf hwf s j.2 b hc).mpr ⟨rfl, rfl⟩
        have hgt2 := hall v₀ hleaf hmatch
        rw [(nfce_leafSW Φ v₀).2.2 j.1 j.2 b c hc rfl] at hgt2
        change c = 2
        interval_cases c
        · split_ifs at hgt2 <;> norm_num at hgt2
        · split_ifs at hgt2 <;> norm_num at hgt2
        · rfl
      · intro j z hz
        let b := profileAssign Φ s ⟨z, by omega⟩
        let c := (s ⟨j.1 + 2, by simp [nfceHardGame_numPlayers]⟩
          ⟨z, mem_infoSetsList_U Φ j.2 (by omega)⟩).1
        have hc : c < 2 :=
          lt_of_lt_of_eq (s ⟨j.1 + 2, by simp [nfceHardGame_numPlayers]⟩
            ⟨z, mem_infoSetsList_U Φ j.2 (by omega)⟩).2
            (nfce_arity_U_know hwf j.2 (z := z) hz)
        let v₀ : Fin (nfceHardGame Φ).nodes.length :=
          ⟨nfceKLeaf Φ.numRounds Φ.terms.length j.1 z b c, nfceHardGame_nodes_length Φ ▸
            (nfceNode_bounds Φ).2.2.2.2.2.1 j.1 j.2 z hz b c hc⟩
        have hleaf : (nfceHardGame Φ).isLeaf v₀.1 = true := by
          simp [EFG.isLeaf_eq, v₀, nfceHardGame_getElem?_KLeaf Φ j.2 hz b hc]
        have hmatch : nfceMatchesProfile (nfceHardGame Φ) s v₀.1 = true :=
          (nfce_matches_KLeaf hwf s j.2 hz b hc).mpr ⟨rfl, rfl⟩
        have hgt2 := hall v₀ hleaf hmatch
        rw [(nfce_leafSW Φ v₀).2.1 j.1 j.2 z hz b c hc rfl] at hgt2
        have hbeq : b = decide (c = 1) := by
          by_contra hne
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hgt2
          norm_num at hgt2
        change c = b.toNat
        rw [hbeq]; interval_cases c <;> rfl
    obtain ⟨v₀, hleaf₀, hmatch₀, hsw₀⟩ := hbad
    rw [nfce_pureSocialWelfare_eq s]
    have hdiff : (∑ v : Fin (nfceHardGame Φ).nodes.length,
        if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s v.1 then
          ((nfceHardGame Φ).chanceReach v.1 : ℝ) *
            (∑ p : Fin (nfceHardGame Φ).numPlayers, ((nfceHardGame Φ).payoff v.1 p.1 : ℝ))
          else 0) ≤
        3 - ((nfceHardGame Φ).chanceReach v₀.1 : ℝ) := by
      have h3 : (3 : ℝ) = ∑ v : Fin (nfceHardGame Φ).nodes.length,
          if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s v.1 then
            ((nfceHardGame Φ).chanceReach v.1 : ℝ) * 3 else 0 := by
        have hfac : (∑ v : Fin (nfceHardGame Φ).nodes.length,
            if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s v.1 then
              ((nfceHardGame Φ).chanceReach v.1 : ℝ) * 3 else 0) =
            (∑ v : Fin (nfceHardGame Φ).nodes.length,
              if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s v.1 then
                ((nfceHardGame Φ).chanceReach v.1 : ℝ) else 0) * 3 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        rw [hfac, hsum1]; ring
      have hle_sum : (∑ v : Fin (nfceHardGame Φ).nodes.length,
          if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s v.1 then
            ((nfceHardGame Φ).chanceReach v.1 : ℝ) *
              (∑ p : Fin (nfceHardGame Φ).numPlayers, ((nfceHardGame Φ).payoff v.1 p.1 : ℝ))
            else 0) +
          ((nfceHardGame Φ).chanceReach v₀.1 : ℝ) ≤
          ∑ v : Fin (nfceHardGame Φ).nodes.length,
            if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s v.1 then
              ((nfceHardGame Φ).chanceReach v.1 : ℝ) * 3 else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
        have hv0_cond : ((nfceHardGame Φ).isLeaf v₀.1 &&
            nfceMatchesProfile (nfceHardGame Φ) s v₀.1) = true := by
          simp [hleaf₀, hmatch₀]
        simp only [hv0_cond, ↓reduceIte]
        have hterm0 : ((nfceHardGame Φ).chanceReach v₀.1 : ℝ) *
            (∑ p : Fin (nfceHardGame Φ).numPlayers, ((nfceHardGame Φ).payoff v₀.1 p.1 : ℝ)) +
            ((nfceHardGame Φ).chanceReach v₀.1 : ℝ) ≤
            ((nfceHardGame Φ).chanceReach v₀.1 : ℝ) * 3 := by
          nlinarith [hnonneg v₀]
        have hrest : (∑ v ∈ Finset.univ.erase v₀,
            if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s v.1 then
              ((nfceHardGame Φ).chanceReach v.1 : ℝ) *
                (∑ p : Fin (nfceHardGame Φ).numPlayers, ((nfceHardGame Φ).payoff v.1 p.1 : ℝ))
              else 0) ≤
            ∑ v ∈ Finset.univ.erase v₀,
              if (nfceHardGame Φ).isLeaf v.1 && nfceMatchesProfile (nfceHardGame Φ) s v.1 then
                ((nfceHardGame Φ).chanceReach v.1 : ℝ) * 3 else 0 := by
          apply Finset.sum_le_sum
          intro v _
          split_ifs with hc
          · rw [Bool.and_eq_true] at hc
            exact mul_le_mul_of_nonneg_left (hsw_le3 v hc.1) (hnonneg v)
          · exact le_rfl
        linarith
      linarith
    have hr := r_allreachable hwf v₀
    have hrR : (((1 : ℚ) / (2 * Φ.numRounds * (Φ.numRounds + 1)) : ℚ) : ℝ) ≤
        ((nfceHardGame Φ).chanceReach v₀.1 : ℝ) := by
      exact_mod_cast hr
    push_cast at hrR
    linarith

/-- **Corollary (`cor:value1plan`)**: A correlation plan `μ` in `G_Φ` achieves social welfare `= 3`
(equivalently `≥ 3`) if and only if every pure strategy profile with positive probability under `μ`
is good. -/
theorem cor_value1plan {Φ : PrenexDNF} (hwf : Φ.WellFormed)
    {μ : (nfceHardGame Φ).PureProfile → ℝ} (hμ : IsMixedStrategy μ) :
    ((nfceHardInstance Φ).objValue μ = 3 ↔ ∀ s, 0 < μ s → GoodProfile hwf s) ∧
    ((nfceHardInstance Φ).objValue μ ≥ 3 ↔ ∀ s, 0 < μ s → GoodProfile hwf s) := by
  have hlin : (nfceHardInstance Φ).objValue μ =
      ∑ s : (nfceHardGame Φ).PureProfile,
        μ s * (nfceHardInstance Φ).objValue ((nfceHardGame Φ).purePlan s) := by
    have hpure : ∀ s : (nfceHardGame Φ).PureProfile,
        (nfceHardInstance Φ).objValue ((nfceHardGame Φ).purePlan s) =
        ∑ p : Fin (nfceHardGame Φ).numPlayers,
          (((List.replicate (Φ.numRounds + 2) (1 : ℚ)).getD p.1 0 : ℚ) : ℝ) *
            nfcePurePayoff (nfceHardGame Φ) p.1 s := by
      intro s
      simp only [EFGInstance.objValue_eq, nfceHardInstance_eq]
      refine Finset.sum_congr rfl fun p _ => by rw [nfceExpPayoff_purePlan_eq_purePayoff]
    simp_rw [hpure]
    simp only [EFGInstance.objValue_eq, nfceHardInstance_eq]
    simp_rw [nfceExpPayoff_eq_sum_purePayoff, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => by ring
  have hsum_prob : (∑ s : (nfceHardGame Φ).PureProfile, μ s) = 1 := hμ.sum_eq_one
  have hle3_each : ∀ s : (nfceHardGame Φ).PureProfile,
      (nfceHardInstance Φ).objValue ((nfceHardGame Φ).purePlan s) ≤ 3 := by
    intro s
    by_cases hg : GoodProfile hwf s
    · rw [(prop_invalidprofile hwf s).1 hg]
    · have hle := (prop_invalidprofile hwf s).2 hg
      have hpos : (0 : ℝ) < 1 / (2 * (Φ.numRounds : ℝ) * ((Φ.numRounds : ℝ) + 1)) := by
        have : (0 : ℝ) < (Φ.numRounds : ℝ) := by exact_mod_cast hwf.1
        positivity
      linarith
  have hle3 : (nfceHardInstance Φ).objValue μ ≤ 3 := by
    rw [hlin]
    calc ∑ s : (nfceHardGame Φ).PureProfile,
            μ s * (nfceHardInstance Φ).objValue ((nfceHardGame Φ).purePlan s)
        ≤ ∑ s : (nfceHardGame Φ).PureProfile, μ s * 3 :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hle3_each s) (hμ.nonneg s)
      _ = (∑ s : (nfceHardGame Φ).PureProfile, μ s) * 3 := (Finset.sum_mul ..).symm
      _ = 3 := by rw [hsum_prob, one_mul]
  have hiff : (nfceHardInstance Φ).objValue μ ≥ 3 ↔ ∀ s, 0 < μ s → GoodProfile hwf s := by
    constructor
    · intro hge s hs
      by_contra hbad
      have hgap : (0 : ℝ) < 1 / (2 * (Φ.numRounds : ℝ) * ((Φ.numRounds : ℝ) + 1)) := by
        have : (0 : ℝ) < (Φ.numRounds : ℝ) := by exact_mod_cast hwf.1
        positivity
      have hlt_s : (nfceHardInstance Φ).objValue ((nfceHardGame Φ).purePlan s) < 3 := by
        linarith [(prop_invalidprofile hwf s).2 hbad]
      have hstrict : (nfceHardInstance Φ).objValue μ < 3 := by
        rw [hlin]
        have hlt_sum : ∑ t : (nfceHardGame Φ).PureProfile,
              μ t * (nfceHardInstance Φ).objValue ((nfceHardGame Φ).purePlan t) <
            ∑ t : (nfceHardGame Φ).PureProfile, μ t * 3 := by
          apply Finset.sum_lt_sum
          · intro t _
            exact mul_le_mul_of_nonneg_left (hle3_each t) (hμ.nonneg t)
          · exact ⟨s, Finset.mem_univ s, mul_lt_mul_of_pos_left hlt_s hs⟩
        rw [← Finset.sum_mul, hsum_prob, one_mul] at hlt_sum
        exact hlt_sum
      linarith
    · intro hall
      rw [hlin]
      have heq : ∑ s : (nfceHardGame Φ).PureProfile,
            μ s * (nfceHardInstance Φ).objValue ((nfceHardGame Φ).purePlan s) =
          ∑ s : (nfceHardGame Φ).PureProfile, μ s * 3 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rcases eq_or_lt_of_le (hμ.nonneg s) with h0 | hpos
        · simp [← h0]
        · rw [(prop_invalidprofile hwf s).1 (hall s hpos)]
      rw [heq, ← Finset.sum_mul, hsum_prob, one_mul]
  exact ⟨⟨fun heq => hiff.mp (le_of_eq heq.symm), fun hall => le_antisymm hle3 (hiff.mpr hall)⟩,
    hiff⟩

/-- Characterization of `nfcePurePayoff`. -/
theorem nfcePurePayoff_eq (G : EFG) (p : ℕ) (s : G.PureProfile) :
    nfcePurePayoff G p s =
      ∑ v : Fin G.nodes.length,
        if G.isLeaf v.1 && nfceMatchesProfile G s v.1 then
          (G.chanceReach v.1 : ℝ) * (G.payoff v.1 p : ℝ)
        else 0 := rfl

end Papers.arxiv_2507_11509

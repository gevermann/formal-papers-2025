module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Hovhannes A.
   Harutyunyan, "Source-Oblivious Broadcast", arXiv:2503.04511,
   https://arxiv.org/abs/2503.04511. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04511.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Source-Oblivious Broadcast: Section 2 Preliminaries

This module formalizes Section 2 (`Preliminaries`) of Pierre Fraigniaud and
Hovhannes A. Harutyunyan, *Source-Oblivious Broadcast* (`arXiv:2503.04511`):

## Main definitions

* `Papers.arxiv_2503_04511.TwoOddCyclesVert`: vertex type of size `4k + 1` for two
  odd cycles `C_{2k+1}` merged at a single cut vertex.
* `Papers.arxiv_2503_04511.twoOddCycles`: the graph `G_k` formed by identifying one
  vertex of two copies of `C_{2k+1}`.

## Main results

* `faBroadcastTime_le_two_mul_iInf_broadcastTimeFrom` (Proposition 1):
  `b_fa(G) ≤ 2 · min_{s ∈ V} b(G, s)` for every graph `G`.
* `faBroadcastTime_le_two_mul_broadcastTime` (Corollary):
  `b_fa(G) ≤ 2 · b(G)` for every graph `G`.
* `broadcastTime_twoOddCycles`: `b(G_k) = 2k + 1` for every `k ≥ 1`.
* `two_mul_add_two_le_faBroadcastTime_twoOddCycles`: `2k + 2 ≤ b_fa(G_k)` for every `k ≥ 1`.
* `exists_infinite_family_broadcastTime_lt_faBroadcastTime`
  (Proposition 2): an infinite family of graphs with
  `b_fa(G) > b(G)`.
-/

public section

namespace Papers.arxiv_2503_04511

section PropositionOne

variable {V : Type*}

private theorem nodup_filterMap_of_inj {α β : Type*} {l : List α} {f : α → Option β}
    (hl : l.Nodup) (hinj : ∀ a b x, f a = some x → f b = some x → a = b) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨ha_not, ht⟩
    rw [List.filterMap_cons]
    cases hfa : f a with
    | none => exact ih ht
    | some x =>
      rw [List.nodup_cons]
      refine ⟨fun hx ↦ ?_, ih ht⟩
      rcases List.mem_filterMap.mp hx with ⟨b, hb_mem, hfb⟩
      have hab : a = b := hinj a b x hfa hfb
      exact ha_not (hab ▸ hb_mem)

private theorem range_split_three {a b c : ℕ} (hab : a ≤ b) (hbc : b < c) :
    List.range c =
      List.range a ++ (List.range (b - a)).map (· + a) ++
        b :: (List.range (c - b - 1)).map (· + (b + 1)) := by
  have h1 : List.range c = List.range (b + 1) ++ (List.range (c - (b + 1))).map (· + (b + 1)) := by
    have hc : c = (b + 1) + (c - (b + 1)) := by omega
    conv_lhs => rw [hc]
    rw [List.range_add]
    congr 1
    exact List.map_congr_left fun x _ ↦ Nat.add_comm _ _
  have h2 : List.range (b + 1) = List.range b ++ [b] := List.range_succ
  have h3 : List.range b = List.range a ++ (List.range (b - a)).map (· + a) := by
    have hb : b = a + (b - a) := by omega
    conv_lhs => rw [hb]
    rw [List.range_add]
    congr 1
    exact List.map_congr_left fun x _ ↦ Nat.add_comm _ _
  rw [h1, h2, h3]
  have hsub : c - (b + 1) = c - b - 1 := by omega
  rw [hsub]
  simp [List.append_assoc]

/-- Given a general broadcast protocol `P` informing all of `V` from `s` in `B` rounds,
there exists a universal list scheme `L` informing all of `V` from every source `u` in at
most `2 * B` rounds. -/
private theorem exists_scheme_two_mul_of_protocol (G : SimpleGraph V) (s : V) {B : ℕ}
    (P : BroadcastProtocol G) (hP : P.informed s B = Set.univ) :
    ∃ L : UniversalListScheme G, ∀ u : V, L.informed u (2 * B) = Set.univ := by
  classical
  have hmem : ∀ v : V, ∃ r, v ∈ P.informed s r := fun v ↦ ⟨B, hP ▸ Set.mem_univ v⟩
  let arrival : V → ℕ := fun v ↦ Nat.find (hmem v)
  have arrival_spec : ∀ v, v ∈ P.informed s (arrival v) := fun v ↦ Nat.find_spec (hmem v)
  have arrival_le : ∀ v, arrival v ≤ B := fun v ↦
    Nat.find_min' (hmem v) (hP ▸ Set.mem_univ v)
  have arrival_min : ∀ v r, r < arrival v → v ∉ P.informed s r := fun v r hr ↦
    Nat.find_min (hmem v) hr
  have arrival_eq_zero_iff : ∀ v, arrival v = 0 ↔ v = s := fun v ↦ by
    constructor
    · intro h0
      have hv := arrival_spec v
      rw [h0, BroadcastProtocol.informed_zero] at hv
      exact hv
    · intro hvs
      subst hvs
      exact Nat.eq_zero_of_le_zero (Nat.find_min' (hmem v) (P.self_mem_informed v 0))
  have exists_parent : ∀ {v : V}, v ≠ s →
      ∃ w ∈ P.informed s (arrival v - 1), P.call (arrival v - 1) w = some v := by
    intro v hne
    have hpos : 0 < arrival v := Nat.pos_of_ne_zero (mt (arrival_eq_zero_iff v).mp hne)
    have hprev : v ∉ P.informed s (arrival v - 1) := arrival_min v _ (by omega)
    have hcur : v ∈ P.informed s ((arrival v - 1) + 1) := by
      have : arrival v - 1 + 1 = arrival v := by omega
      rw [this]
      exact arrival_spec v
    rw [BroadcastProtocol.mem_informed_succ] at hcur
    exact hcur.resolve_left hprev
  let parent : V → V := fun v ↦
    if h : v = s then s else Classical.choose (exists_parent h)
  have parent_mem : ∀ {v : V}, v ≠ s → parent v ∈ P.informed s (arrival v - 1) := by
    intro v hne
    simp only [parent, hne, ↓reduceDIte]
    exact (Classical.choose_spec (exists_parent hne)).1
  have parent_call : ∀ {v : V}, v ≠ s → P.call (arrival v - 1) (parent v) = some v := by
    intro v hne
    simp only [parent, hne, ↓reduceDIte]
    exact (Classical.choose_spec (exists_parent hne)).2
  have adj_parent : ∀ {v : V}, v ≠ s → G.Adj (parent v) v := fun hne ↦
    P.adj_of_call _ _ _ (parent_call hne)
  have arrival_parent_le : ∀ {v : V}, v ≠ s → arrival (parent v) ≤ arrival v - 1 := by
    intro v hne
    exact Nat.find_min' (hmem (parent v)) (parent_mem hne)
  have arrival_parent_lt : ∀ {v : V}, v ≠ s → arrival (parent v) < arrival v := by
    intro v hne
    have hpos : 0 < arrival v := Nat.pos_of_ne_zero (mt (arrival_eq_zero_iff v).mp hne)
    have hle := arrival_parent_le hne
    omega
  let childAt : V → ℕ → Option V := fun w r ↦
    match P.call r w with
    | some u => if u ≠ s ∧ parent u = w ∧ arrival u = r + 1 then some u else none
    | none => none
  have childAt_spec : ∀ {w r u}, childAt w r = some u →
      P.call r w = some u ∧ u ≠ s ∧ parent u = w ∧ arrival u = r + 1 := by
    intro w r u h
    simp only [childAt] at h
    cases hc : P.call r w with
    | none => simp [hc] at h
    | some z =>
      simp only [hc] at h
      by_cases hcond : z ≠ s ∧ parent z = w ∧ arrival z = r + 1
      · have hzu : z = u := by simpa [hcond] using h
        subst hzu
        exact ⟨rfl, hcond⟩
      · simp [hcond] at h
  let children : V → List V := fun w ↦ (List.range B).filterMap (childAt w)
  have children_nodup : ∀ w, (children w).Nodup := fun w ↦ by
    refine nodup_filterMap_of_inj List.nodup_range fun r₁ r₂ u h₁ h₂ ↦ ?_
    have ha₁ := (childAt_spec h₁).2.2.2
    have ha₂ := (childAt_spec h₂).2.2.2
    omega
  have children_adj : ∀ w u, u ∈ children w → G.Adj w u := by
    intro w u hu
    rcases List.mem_filterMap.mp hu with ⟨r, _, hr⟩
    exact P.adj_of_call r w u (childAt_spec hr).1
  have parent_notMem_children : ∀ {w : V}, w ≠ s → parent w ∉ children w := by
    intro w hne hmem_c
    rcases List.mem_filterMap.mp hmem_c with ⟨r, _, hr⟩
    obtain ⟨_, hp_ne, hp_par, _⟩ := childAt_spec hr
    have hlt1 : arrival (parent w) < arrival w := arrival_parent_lt hne
    have hlt2 : arrival (parent (parent w)) < arrival (parent w) := arrival_parent_lt hp_ne
    rw [hp_par] at hlt2
    omega
  let L : UniversalListScheme G :=
    { list := fun v ↦ if v = s then children s else parent v :: children v
      adj_of_mem := fun v u hu ↦ by
        by_cases hv : v = s
        · simp only [hv, ↓reduceIte] at hu
          exact hv ▸ children_adj s u hu
        · simp only [hv, ↓reduceIte] at hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact (adj_parent hv).symm
          · exact children_adj v u hu'
      nodup := fun v ↦ by
        by_cases hv : v = s
        · simp only [hv, ↓reduceIte]
          exact children_nodup s
        · simp only [hv, ↓reduceIte]
          exact List.nodup_cons.mpr ⟨parent_notMem_children hv, children_nodup v⟩ }
  refine ⟨L, fun u ↦ ?_⟩
  -- Phase 1 (upward): any vertex `v` at arrival depth `k` informs the root `s` within `k` rounds.
  have upward : ∀ k : ℕ, ∀ v : V, arrival v = k → ∀ t : ℕ,
      v ∈ L.informed u t → s ∈ L.informed u (t + k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hkv t hvt
      by_cases hvs : v = s
      · subst hvs
        have hk0 : k = 0 := by rw [← hkv, (arrival_eq_zero_iff v).mpr rfl]
        simpa [hk0] using hvt
      · have hlist_v : L.list v = [] ++ [] ++ parent v :: children v := by
          simp [L, hvs]
        have hpar_inf : parent v ∈ L.informed u (t + 1) := by
          simpa using L.informed_of_prefix_mid u hlist_v hvt (by simp)
        have hlt : arrival (parent v) < k := hkv ▸ arrival_parent_lt hvs
        have hreach := ih (arrival (parent v)) hlt (parent v) rfl (t + 1) hpar_inf
        exact L.informed_mono u (by omega) hreach
  have hs_B : s ∈ L.informed u B := by
    have hreach := upward (arrival u) u rfl 0 (L.self_mem_informed u 0)
    rw [zero_add] at hreach
    exact L.informed_mono u (arrival_le u) hreach
  -- Phase 2 (downward): every vertex `v` is informed by round `B + arrival v`.
  have downward : ∀ k : ℕ, ∀ v : V, arrival v = k → v ∈ L.informed u (B + k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hkv
      by_cases hvs : v = s
      · subst hvs
        have hk0 : k = 0 := by rw [← hkv, (arrival_eq_zero_iff v).mpr rfl]
        simpa [hk0] using hs_B
      · set w := parent v with hw_def
        have hpos : 0 < arrival v := Nat.pos_of_ne_zero (mt (arrival_eq_zero_iff v).mp hvs)
        set r := arrival v - 1 with hr_def
        have hr_lt : r < B := by have := arrival_le v; omega
        have haw_le : arrival w ≤ r := arrival_parent_le hvs
        have haw_lt : arrival w < k := hkv ▸ arrival_parent_lt hvs
        have hw_inf : w ∈ L.informed u (B + arrival w) := ih (arrival w) haw_lt w rfl
        have hsplit_range : List.range B =
            List.range (arrival w) ++ (List.range (r - arrival w)).map (· + arrival w) ++
              r :: (List.range (B - r - 1)).map (· + (r + 1)) :=
          range_split_three haw_le hr_lt
        have hpref_empty : (List.range (arrival w)).filterMap (childAt w) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro r' hr'
          rw [List.mem_range] at hr'
          cases hc : childAt w r' with
          | none => rfl
          | some z =>
            obtain ⟨_, hz_ne, hz_par, hz_arr⟩ := childAt_spec hc
            have hle_z := arrival_parent_le hz_ne
            rw [hz_par, hz_arr] at hle_z
            omega
        have hchild_r : childAt w r = some v := by
          have hpc : P.call r w = some v := parent_call hvs
          have hcond : v ≠ s ∧ parent v = w ∧ arrival v = r + 1 := ⟨hvs, rfl, by omega⟩
          simp [childAt, hpc, hcond]
        have hchildren_eq :
            children w =
              ((List.range (r - arrival w)).map (· + arrival w)).filterMap (childAt w) ++
                v :: ((List.range (B - r - 1)).map (· + (r + 1))).filterMap (childAt w) := by
          simp only [children, hsplit_range, List.filterMap_append, List.filterMap_cons,
            hpref_empty, List.nil_append, hchild_r]
        set mid := ((List.range (r - arrival w)).map (· + arrival w)).filterMap (childAt w)
        set rest := ((List.range (B - r - 1)).map (· + (r + 1))).filterMap (childAt w)
        have hmid_len : mid.length ≤ r - arrival w := by
          calc mid.length
              ≤ ((List.range (r - arrival w)).map (· + arrival w)).length :=
                List.length_filterMap_le _ _
            _ = r - arrival w := by simp
        have hv_reach : v ∈ L.informed u (B + arrival w + mid.length + 1) := by
          by_cases hws : w = s
          · have hlist_w : L.list w = [] ++ mid ++ v :: rest := by
              simp only [L, hws, ↓reduceIte, List.nil_append]
              rw [← hws, hchildren_eq]
            exact L.informed_of_prefix_mid u hlist_w hw_inf (by simp)
          · have hlist_w : L.list w = [parent w] ++ mid ++ v :: rest := by
              simp [L, hws, hchildren_eq]
            have hpw_lt : arrival (parent w) < arrival w := arrival_parent_lt hws
            have hpw_inf : parent w ∈ L.informed u (B + arrival w) :=
              L.informed_mono u (by omega)
                (ih (arrival (parent w)) (lt_trans hpw_lt haw_lt) (parent w) rfl)
            exact L.informed_of_prefix_mid u hlist_w hw_inf (by simpa using hpw_inf)
        exact L.informed_mono u (by omega) hv_reach
  ext v
  simp only [Set.mem_univ, iff_true]
  exact L.informed_mono u (by have := arrival_le v; omega) (downward (arrival v) v rfl)

/-- **Proposition 1:** For every graph `G = (V, E)`,
`b_fa(G) ≤ 2 · min_{s ∈ V} b(G, s)`. -/
theorem faBroadcastTime_le_two_mul_iInf_broadcastTimeFrom (G : SimpleGraph V) :
    faBroadcastTime G ≤ 2 * ⨅ s : V, broadcastTimeFrom G s := by
  cases hinf : ⨅ s : V, broadcastTimeFrom G s with
  | top =>
    have h2 : (2 : ℕ∞) * ⊤ = ⊤ := WithTop.mul_top (by decide)
    rw [h2]
    exact le_top
  | coe B =>
    have hex : ∃ s : V, broadcastTimeFrom G s ≤ B := by
      by_contra hnone
      push Not at hnone
      have hlb : ((B + 1 : ℕ) : ℕ∞) ≤ ⨅ s : V, broadcastTimeFrom G s := by
        refine le_iInf fun s ↦ ?_
        have hgt : (B : ℕ∞) < broadcastTimeFrom G s := hnone s
        cases hv : broadcastTimeFrom G s with
        | top => exact le_top
        | coe m =>
          rw [hv] at hgt
          exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hgt)
      rw [hinf] at hlb
      exact absurd (Nat.cast_le.mp hlb) (by omega)
    obtain ⟨s, hs⟩ := hex
    obtain ⟨P, hP⟩ := broadcastTimeFrom_le_iff.mp hs
    obtain ⟨L, hL⟩ := exists_scheme_two_mul_of_protocol G s P hP
    have hle : faBroadcastTime G ≤ ((2 * B : ℕ) : ℕ∞) := faBroadcastTime_le_of_scheme L hL
    simpa [Nat.cast_mul] using hle

/-- **Corollary (Section 2):** For every graph `G`, `b_fa(G) ≤ 2 · b(G)`. -/
theorem faBroadcastTime_le_two_mul_broadcastTime (G : SimpleGraph V) :
    faBroadcastTime G ≤ 2 * broadcastTime G := by
  by_cases hne : Nonempty V
  · obtain ⟨s⟩ := hne
    have hle : ⨅ s' : V, broadcastTimeFrom G s' ≤ broadcastTime G :=
      (iInf_le (broadcastTimeFrom G) s).trans (broadcastTimeFrom_le_broadcastTime G s)
    exact (faBroadcastTime_le_two_mul_iInf_broadcastTimeFrom G).trans
      (mul_le_mul_right hle 2)
  · have hemp : IsEmpty V := not_nonempty_iff.mp hne
    have hzero : faBroadcastTime G ≤ (0 : ℕ) :=
      faBroadcastTime_le_of_scheme (UniversalListScheme.empty G) fun s ↦ (hemp.false s).elim
    exact hzero.trans bot_le

end PropositionOne

section PropositionTwo

/-- Vertex set of the graph `G_k` obtained by merging two odd cycles `C_{2k+1}` at a single
cut vertex (`none` is the cut vertex; `some (b, i)` is vertex `i` of cycle `b`). -/
abbrev TwoOddCyclesVert (k : ℕ) : Type := Option (Bool × Fin (2 * k))

theorem card_twoOddCyclesVert (k : ℕ) :
    Fintype.card (TwoOddCyclesVert k) = 4 * k + 1 := by
  simp only [TwoOddCyclesVert, Fintype.card_option, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin]
  ring

/-- The graph `G_k` on `4k + 1` vertices obtained by merging two cycles `C_{2k+1}` at a cut
vertex `none` (Section 2, proof of Proposition 2). -/
def twoOddCycles (k : ℕ) : SimpleGraph (TwoOddCyclesVert k) where
  Adj u v :=
    match u, v with
    | none, some (_, i) => i.val = 0 ∨ i.val = 2 * k - 1
    | some (_, i), none => i.val = 0 ∨ i.val = 2 * k - 1
    | some (b₁, i), some (b₂, j) => b₁ = b₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
    | none, none => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp only at h ⊢
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | none => exact h
    | some p => omega⟩

private theorem twoOddCycles_adj_none_some (k : ℕ) (b : Bool) (i : Fin (2 * k)) :
    (twoOddCycles k).Adj none (some (b, i)) ↔ i.val = 0 ∨ i.val = 2 * k - 1 := by
  rfl

private theorem twoOddCycles_adj_some_none (k : ℕ) (b : Bool) (i : Fin (2 * k)) :
    (twoOddCycles k).Adj (some (b, i)) none ↔ i.val = 0 ∨ i.val = 2 * k - 1 := by
  rfl

private theorem twoOddCycles_adj_some_some (k : ℕ) (b₁ b₂ : Bool) (i j : Fin (2 * k)) :
    (twoOddCycles k).Adj (some (b₁, i)) (some (b₂, j)) ↔
      b₁ = b₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  rfl

/-- Automorphism of `twoOddCycles k` swapping the two cycles. -/
private def swapSideIso (k : ℕ) : twoOddCycles k ≃g twoOddCycles k where
  toFun
    | none => none
    | some (b, i) => some (!b, i)
  invFun
    | none => none
    | some (b, i) => some (!b, i)
  left_inv u := by cases u <;> simp
  right_inv u := by cases u <;> simp
  map_rel_iff' {u v} := by
    cases u <;> cases v <;> simp [twoOddCycles]

/-- Automorphism of `twoOddCycles k` reversing the order of vertices along cycle `b₀`. -/
private def flipCycleIso (k : ℕ) (b₀ : Bool) : twoOddCycles k ≃g twoOddCycles k where
  toFun
    | none => none
    | some (b, i) =>
      if b = b₀ then some (b, ⟨2 * k - 1 - i.val, by omega⟩) else some (b, i)
  invFun
    | none => none
    | some (b, i) =>
      if b = b₀ then some (b, ⟨2 * k - 1 - i.val, by omega⟩) else some (b, i)
  left_inv u := by
    cases u with
    | none => rfl
    | some p =>
      rcases p with ⟨b, i⟩
      by_cases hb : b = b₀
      · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
        ext; dsimp; omega
      · simp [hb]
  right_inv u := by
    cases u with
    | none => rfl
    | some p =>
      rcases p with ⟨b, i⟩
      by_cases hb : b = b₀
      · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
        ext; dsimp; omega
      · simp [hb]
  map_rel_iff' {u v} := by
    dsimp only [Equiv.coe_fn_mk]
    cases u with
    | none =>
      cases v with
      | none => simp [twoOddCycles]
      | some q =>
        rcases q with ⟨b, i⟩
        by_cases hb : b = b₀
        · simp only [hb, ↓reduceIte, twoOddCycles_adj_none_some]
          omega
        · simp [hb]
    | some p =>
      rcases p with ⟨b₁, i⟩
      cases v with
      | none =>
        by_cases hb : b₁ = b₀
        · simp only [hb, ↓reduceIte, twoOddCycles_adj_some_none]
          omega
        · simp [hb]
      | some q =>
        rcases q with ⟨b₂, j⟩
        by_cases hb1 : b₁ = b₀ <;> by_cases hb2 : b₂ = b₀
        · subst hb1; subst hb2
          simp only [↓reduceIte, twoOddCycles_adj_some_some]
          constructor <;> rintro ⟨heq, hstep⟩ <;> exact ⟨heq, by omega⟩
        · subst hb1
          simp only [hb2, ↓reduceIte, twoOddCycles_adj_some_some]
          constructor <;> rintro ⟨heq, _⟩ <;> exact absurd heq.symm hb2
        · subst hb2
          simp [hb1, twoOddCycles_adj_some_some]
        · simp only [hb1, hb2, ↓reduceIte, twoOddCycles_adj_some_some]

/-- Helper: general broadcast from `none` in `twoOddCycles k` takes at most `2 * k + 1` rounds. -/
private theorem broadcastTimeFrom_twoOddCycles_none (k : ℕ) (hk : 1 ≤ k) :
    broadcastTimeFrom (twoOddCycles k) none ≤ (2 * k + 1 : ℕ) := by
  let P : BroadcastProtocol (twoOddCycles k) :=
    { call := fun r u ↦
        match u with
        | none =>
          if r = 0 then some (some (false, ⟨0, by omega⟩))
          else if r = 1 then some (some (true, ⟨0, by omega⟩))
          else if r = 2 then some (some (true, ⟨2 * k - 1, by omega⟩))
          else none
        | some (false, i) =>
          if h : i.val + 1 < 2 * k then some (some (false, ⟨i.val + 1, h⟩)) else none
        | some (true, i) =>
          if h : i.val + 1 < k then some (some (true, ⟨i.val + 1, by omega⟩))
          else if h2 : k < i.val then some (some (true, ⟨i.val - 1, by omega⟩))
          else none
      adj_of_call := fun r u v hcall ↦ by
        cases u with
        | none =>
          dsimp only at hcall
          split_ifs at hcall <;>
            cases hcall <;>
            simp [twoOddCycles_adj_none_some]
        | some p =>
          rcases p with ⟨b, i⟩
          cases b <;> dsimp only at hcall
          · split_ifs at hcall with h
            · cases hcall
              simp [twoOddCycles_adj_some_some]
          · split_ifs at hcall with h1 h2
            · cases hcall
              simp [twoOddCycles_adj_some_some]
            · cases hcall
              simp only [twoOddCycles_adj_some_some, true_and]
              omega }
  refine broadcastTimeFrom_le_of_informed P ?_
  have hfalse : ∀ j : ℕ, (hj : j < 2 * k) →
      some (false, ⟨j, hj⟩) ∈ P.informed none (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [BroadcastProtocol.mem_informed_succ]
      right
      exact ⟨none, P.self_mem_informed none 0, by simp [P]⟩
    | succ j ih =>
      intro hj
      rw [BroadcastProtocol.mem_informed_succ]
      right
      refine ⟨some (false, ⟨j, by omega⟩), ih (by omega), ?_⟩
      simp [P, hj]
  have htrue_lo : ∀ j : ℕ, (hj : j < k) →
      some (true, ⟨j, by omega⟩) ∈ P.informed none (j + 2) := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [BroadcastProtocol.mem_informed_succ]
      right
      exact ⟨none, P.self_mem_informed none 1, by simp [P]⟩
    | succ j ih =>
      intro hj
      rw [BroadcastProtocol.mem_informed_succ]
      right
      refine ⟨some (true, ⟨j, by omega⟩), ih (by omega), ?_⟩
      simp [P, hj]
  have htrue_hi : ∀ j : ℕ, (hj : j < k) →
      some (true, ⟨2 * k - 1 - j, by omega⟩) ∈ P.informed none (j + 3) := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [BroadcastProtocol.mem_informed_succ]
      right
      exact ⟨none, P.self_mem_informed none 2, by simp [P]⟩
    | succ j ih =>
      intro hj
      rw [BroadcastProtocol.mem_informed_succ]
      right
      refine ⟨some (true, ⟨2 * k - 1 - j, by omega⟩), ih (by omega), ?_⟩
      have h1 : ¬ (2 * k - 1 - j + 1 < k) := by omega
      have h2 : k < 2 * k - 1 - j := by omega
      have heq : (⟨2 * k - 1 - j - 1, by omega⟩ : Fin (2 * k)) =
          ⟨2 * k - 1 - (j + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [P, h1, h2, ↓reduceDIte, heq]
  ext u
  simp only [Set.mem_univ, iff_true]
  cases u with
  | none => exact P.self_mem_informed none _
  | some p =>
    rcases p with ⟨b, i⟩
    cases b
    · exact P.informed_mono none (by omega) (hfalse i.val i.isLt)
    · by_cases hi : i.val < k
      · exact P.informed_mono none (by omega) (htrue_lo i.val hi)
      · have hj : 2 * k - 1 - i.val < k := by omega
        have heq : (⟨2 * k - 1 - (2 * k - 1 - i.val), by omega⟩ : Fin (2 * k)) = i :=
          Fin.ext (by dsimp; omega)
        have hmem := htrue_hi (2 * k - 1 - i.val) hj
        rw [heq] at hmem
        exact P.informed_mono none (by omega) hmem

/-- Helper: general broadcast from `some (false, i₀)` with `i₀ < k` takes at most `2 * k + 1`
rounds. -/
private theorem broadcastTimeFrom_twoOddCycles_false_lt (k : ℕ) (hk : 1 ≤ k)
    (i₀ : Fin (2 * k)) (hi₀ : i₀.val < k) :
    broadcastTimeFrom (twoOddCycles k) (some (false, i₀)) ≤ (2 * k + 1 : ℕ) := by
  let s : TwoOddCyclesVert k := some (false, i₀)
  let r_c : ℕ := i₀.val + 1
  let P : BroadcastProtocol (twoOddCycles k) :=
    { call := fun r u ↦
        match u with
        | none =>
          if r = r_c then some (some (true, ⟨0, by omega⟩))
          else if r = r_c + 1 then some (some (true, ⟨2 * k - 1, by omega⟩))
          else none
        | some (false, i) =>
          if i = i₀ then
            if r = 0 then
              if h : 0 < i₀.val then some (some (false, ⟨i₀.val - 1, by omega⟩))
              else some none
            else if h2 : i₀.val + 1 < 2 * k then some (some (false, ⟨i₀.val + 1, h2⟩))
            else none
          else if i.val < i₀.val then
            if h : 0 < i.val then some (some (false, ⟨i.val - 1, by omega⟩))
            else some none
          else
            if h : i.val + 1 < 2 * k then some (some (false, ⟨i.val + 1, h⟩))
            else none
        | some (true, i) =>
          if h : i.val + 1 < k then some (some (true, ⟨i.val + 1, by omega⟩))
          else if h2 : k < i.val then some (some (true, ⟨i.val - 1, by omega⟩))
          else none
      adj_of_call := fun r u v hcall ↦ by
        cases u with
        | none =>
          dsimp only at hcall
          split_ifs at hcall <;>
            cases hcall <;>
            simp [twoOddCycles_adj_none_some]
        | some p =>
          rcases p with ⟨b, i⟩
          cases b <;> dsimp only at hcall
          · split_ifs at hcall with h1 h2 h3 h4 h5 h6 h7
            · cases hcall; rw [h1, twoOddCycles_adj_some_some]; refine ⟨rfl, ?_⟩; dsimp; omega
            · cases hcall; rw [h1, twoOddCycles_adj_some_none]; omega
            · cases hcall; rw [h1, twoOddCycles_adj_some_some]; refine ⟨rfl, ?_⟩; dsimp; omega
            · cases hcall; rw [twoOddCycles_adj_some_some]; refine ⟨rfl, ?_⟩; dsimp; omega
            · cases hcall; rw [twoOddCycles_adj_some_none]; omega
            · cases hcall; rw [twoOddCycles_adj_some_some]; refine ⟨rfl, ?_⟩; dsimp; omega
          · split_ifs at hcall with h1 h2
            · cases hcall
              simp [twoOddCycles_adj_some_some]
            · cases hcall
              simp only [twoOddCycles_adj_some_some, true_and]
              omega }
  refine broadcastTimeFrom_le_of_informed P ?_
  have hleft : ∀ d : ℕ, (hd : d ≤ i₀.val) →
      some (false, ⟨i₀.val - d, by omega⟩) ∈ P.informed s d := by
    intro d
    induction d with
    | zero =>
      intro _
      have : (⟨i₀.val - 0, by omega⟩ : Fin (2 * k)) = i₀ := Fin.ext (by simp)
      rw [this]
      exact P.self_mem_informed s 0
    | succ d ih =>
      intro hd
      rw [BroadcastProtocol.mem_informed_succ]
      right
      refine ⟨some (false, ⟨i₀.val - d, by omega⟩), ih (by omega), ?_⟩
      by_cases hd0 : d = 0
      · subst hd0
        have heq : (⟨i₀.val - 0, by omega⟩ : Fin (2 * k)) = i₀ := Fin.ext (by simp)
        have hpos : 0 < i₀.val := by omega
        simp only [P, heq, ↓reduceIte, hpos, ↓reduceDIte]
      · have hne : (⟨i₀.val - d, by omega⟩ : Fin (2 * k)) ≠ i₀ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hlt : i₀.val - d < i₀.val := by omega
        have hpos : 0 < i₀.val - d := by omega
        have hsub : (⟨i₀.val - d - 1, by omega⟩ : Fin (2 * k)) =
            ⟨i₀.val - (d + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [P, hne, hlt, hpos, ↓reduceIte, ↓reduceDIte, hsub]
  have hcenter : none ∈ P.informed s r_c := by
    rw [BroadcastProtocol.mem_informed_succ]
    right
    refine ⟨some (false, ⟨0, by omega⟩), ?_, ?_⟩
    · have := hleft i₀.val le_rfl
      have h0 : (⟨i₀.val - i₀.val, by omega⟩ : Fin (2 * k)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [h0, r_c] using this
    · by_cases hi0 : i₀.val = 0
      · have heq : (⟨0, by omega⟩ : Fin (2 * k)) = i₀ := Fin.ext hi0.symm
        simp [P, heq, hi0]
      · have hne : (⟨0, by omega⟩ : Fin (2 * k)) ≠ i₀ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hlt : 0 < i₀.val := by omega
        simp [P, hne, hlt]
  have hright : ∀ d : ℕ, (hd : i₀.val + d + 1 < 2 * k) →
      some (false, ⟨i₀.val + d + 1, hd⟩) ∈ P.informed s (d + 2) := by
    intro d
    induction d with
    | zero =>
      intro hd
      rw [BroadcastProtocol.mem_informed_succ]
      right
      refine ⟨s, P.self_mem_informed s 1, ?_⟩
      simp [P, s, hd]
    | succ d ih =>
      intro hd
      rw [BroadcastProtocol.mem_informed_succ]
      right
      refine ⟨some (false, ⟨i₀.val + d + 1, by omega⟩), ih (by omega), ?_⟩
      have hne : (⟨i₀.val + d + 1, by omega⟩ : Fin (2 * k)) ≠ i₀ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hnlt : ¬ (i₀.val + d + 1 < i₀.val) := by omega
      have heq : (⟨i₀.val + d + 1 + 1, by omega⟩ : Fin (2 * k)) =
          ⟨i₀.val + (d + 1) + 1, hd⟩ := Fin.ext (by dsimp; omega)
      simp only [P, hne, hnlt, ↓reduceIte, show i₀.val + d + 1 + 1 < 2 * k by omega, ↓reduceDIte,
        heq]
  have htrue_lo : ∀ j : ℕ, (hj : j < k) →
      some (true, ⟨j, by omega⟩) ∈ P.informed s (r_c + j + 1) := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [Nat.add_zero, BroadcastProtocol.mem_informed_succ]
      right
      exact ⟨none, hcenter, by simp [P]⟩
    | succ j ih =>
      intro hj
      have : r_c + (j + 1) + 1 = (r_c + j + 1) + 1 := by omega
      rw [this, BroadcastProtocol.mem_informed_succ]
      right
      refine ⟨some (true, ⟨j, by omega⟩), ih (by omega), ?_⟩
      simp [P, hj]
  have htrue_hi : ∀ j : ℕ, (hj : j < k) →
      some (true, ⟨2 * k - 1 - j, by omega⟩) ∈ P.informed s (r_c + j + 2) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have : r_c + 0 + 2 = (r_c + 1) + 1 := by omega
      rw [this, BroadcastProtocol.mem_informed_succ]
      right
      exact ⟨none, P.informed_subset_succ s r_c hcenter, by simp [P]⟩
    | succ j ih =>
      intro hj
      have : r_c + (j + 1) + 2 = (r_c + j + 2) + 1 := by omega
      rw [this, BroadcastProtocol.mem_informed_succ]
      right
      refine ⟨some (true, ⟨2 * k - 1 - j, by omega⟩), ih (by omega), ?_⟩
      have h1 : ¬ (2 * k - 1 - j + 1 < k) := by omega
      have h2 : k < 2 * k - 1 - j := by omega
      have heq : (⟨2 * k - 1 - j - 1, by omega⟩ : Fin (2 * k)) =
          ⟨2 * k - 1 - (j + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [P, h1, h2, ↓reduceDIte, heq]
  ext u
  simp only [Set.mem_univ, iff_true]
  cases u with
  | none => exact P.informed_mono s (by omega) hcenter
  | some p =>
    rcases p with ⟨b, i⟩
    cases b
    · by_cases hi : i.val ≤ i₀.val
      · have hmem := hleft (i₀.val - i.val) (by omega)
        have heq : (⟨i₀.val - (i₀.val - i.val), by omega⟩ : Fin (2 * k)) = i :=
          Fin.ext (by dsimp; omega)
        rw [heq] at hmem
        exact P.informed_mono s (by omega) hmem
      · have hmem := hright (i.val - i₀.val - 1) (by omega)
        have heq : (⟨i₀.val + (i.val - i₀.val - 1) + 1, by omega⟩ : Fin (2 * k)) = i :=
          Fin.ext (by dsimp; omega)
        rw [heq] at hmem
        exact P.informed_mono s (by omega) hmem
    · by_cases hi : i.val < k
      · exact P.informed_mono s (by omega) (htrue_lo i.val hi)
      · have hj : 2 * k - 1 - i.val < k := by omega
        have hmem := htrue_hi (2 * k - 1 - i.val) hj
        have heq : (⟨2 * k - 1 - (2 * k - 1 - i.val), by omega⟩ : Fin (2 * k)) = i :=
          Fin.ext (by dsimp; omega)
        rw [heq] at hmem
        exact P.informed_mono s (by omega) hmem

/-- Upper bound `b(G_k) ≤ 2k + 1` for every `k ≥ 1`. -/
theorem broadcastTime_twoOddCycles_le (k : ℕ) (hk : 1 ≤ k) :
    broadcastTime (twoOddCycles k) ≤ (2 * k + 1 : ℕ) := by
  refine broadcastTime_le_of_forall fun u ↦ ?_
  cases u with
  | none => exact broadcastTimeFrom_twoOddCycles_none k hk
  | some p =>
    rcases p with ⟨b, i⟩
    cases b
    · by_cases hi : i.val < k
      · exact broadcastTimeFrom_twoOddCycles_false_lt k hk i hi
      · let e := flipCycleIso k false
        have hcongr := broadcastTimeFrom_congr e (some (false, ⟨2 * k - 1 - i.val, by omega⟩))
        have heval : e (some (false, ⟨2 * k - 1 - i.val, by omega⟩)) = some (false, i) := by
          simp only [e, flipCycleIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq, true_and]
          ext; dsimp; omega
        rw [heval] at hcongr
        rw [hcongr]
        exact broadcastTimeFrom_twoOddCycles_false_lt k hk ⟨2 * k - 1 - i.val, by omega⟩
          (by dsimp; omega)
    · let e := swapSideIso k
      have hcongr := broadcastTimeFrom_congr e (some (false, i))
      have heval : e (some (false, i)) = some (true, i) := rfl
      rw [heval] at hcongr
      rw [hcongr]
      by_cases hi : i.val < k
      · exact broadcastTimeFrom_twoOddCycles_false_lt k hk i hi
      · let e2 := flipCycleIso k false
        have hcongr2 := broadcastTimeFrom_congr e2 (some (false, ⟨2 * k - 1 - i.val, by omega⟩))
        have heval2 : e2 (some (false, ⟨2 * k - 1 - i.val, by omega⟩)) = some (false, i) := by
          simp only [e2, flipCycleIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq, true_and]
          ext; dsimp; omega
        rw [heval2] at hcongr2
        rw [hcongr2]
        exact broadcastTimeFrom_twoOddCycles_false_lt k hk ⟨2 * k - 1 - i.val, by omega⟩
          (by dsimp; omega)

/-- Cycle-from-cut-vertex propagation lower bound: if no vertex of cycle `true` is informed at
round `r₀`, then at round `r₀ + k` at least one vertex of cycle `true` remains uninformed. -/
private theorem exists_uninformed_true_of_none_informed {k : ℕ} (hk : 1 ≤ k)
    (P : BroadcastProtocol (twoOddCycles k)) (s : TwoOddCyclesVert k) {r₀ : ℕ}
    (hclear : ∀ i : Fin (2 * k), some (true, i) ∉ P.informed s r₀) :
    ∃ i : Fin (2 * k), some (true, i) ∉ P.informed s (r₀ + k) := by
  have hstep1 : ∀ i : Fin (2 * k), some (true, i) ∈ P.informed s (r₀ + 1) →
      P.call r₀ none = some (some (true, i)) := by
    intro i hi
    rw [BroadcastProtocol.mem_informed_succ] at hi
    rcases hi with hprev | ⟨v, hv, hcall⟩
    · exact absurd hprev (hclear i)
    · have hadj := P.adj_of_call r₀ v _ hcall
      cases v with
      | none => exact hcall
      | some p =>
        rcases p with ⟨b, j⟩
        rw [twoOddCycles_adj_some_some] at hadj
        rcases hadj with ⟨rfl, _⟩
        exact absurd hv (hclear j)
  by_cases hcall0 : P.call r₀ none = some (some (true, ⟨0, by omega⟩))
  · have hinv : ∀ d : ℕ, ∀ i : Fin (2 * k),
        some (true, i) ∈ P.informed s (r₀ + 1 + d) →
          i.val ≤ d ∨ (1 ≤ d ∧ 2 * k - 1 - i.val ≤ d - 1) := by
      intro d
      induction d with
      | zero =>
        intro i hi
        have h := hstep1 i hi
        rw [hcall0] at h
        have hval : i = ⟨0, by omega⟩ := by
          have := Option.some.inj (Option.some.inj h)
          exact (Prod.mk.inj this).2.symm
        left
        simp [hval]
      | succ d ih =>
        intro i hi
        have heq : r₀ + 1 + (d + 1) = (r₀ + 1 + d) + 1 := by omega
        rw [heq, BroadcastProtocol.mem_informed_succ] at hi
        rcases hi with hprev | ⟨v, hv, hcall⟩
        · rcases ih i hprev with h1 | ⟨hd, h2⟩
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega, by omega⟩
        · have hadj := P.adj_of_call _ v _ hcall
          cases v with
          | none =>
            rw [twoOddCycles_adj_none_some] at hadj
            rcases hadj with h0 | hlast
            · exact Or.inl (by omega)
            · exact Or.inr ⟨by omega, by omega⟩
          | some p =>
            rcases p with ⟨b, j⟩
            rw [twoOddCycles_adj_some_some] at hadj
            rcases hadj with ⟨rfl, hstep⟩
            rcases ih j hv with h1 | ⟨hd, h2⟩
            · exact Or.inl (by omega)
            · exact Or.inr ⟨by omega, by omega⟩
    refine ⟨⟨k, by omega⟩, fun hmem ↦ ?_⟩
    have hbound := hinv (k - 1) ⟨k, by omega⟩ (P.informed_mono s (by omega) hmem)
    dsimp only at hbound
    omega
  · have hinv : ∀ d : ℕ, ∀ i : Fin (2 * k),
        some (true, i) ∈ P.informed s (r₀ + 1 + d) →
          2 * k - 1 - i.val ≤ d ∨ (1 ≤ d ∧ i.val ≤ d - 1) := by
      intro d
      induction d with
      | zero =>
        intro i hi
        have h := hstep1 i hi
        have hadj := P.adj_of_call r₀ none _ h
        rw [twoOddCycles_adj_none_some] at hadj
        rcases hadj with h0 | hlast
        · exfalso
          have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
          rw [hi0] at h
          exact hcall0 h
        · left; omega
      | succ d ih =>
        intro i hi
        have heq : r₀ + 1 + (d + 1) = (r₀ + 1 + d) + 1 := by omega
        rw [heq, BroadcastProtocol.mem_informed_succ] at hi
        rcases hi with hprev | ⟨v, hv, hcall⟩
        · rcases ih i hprev with h1 | ⟨hd, h2⟩
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega, by omega⟩
        · have hadj := P.adj_of_call _ v _ hcall
          cases v with
          | none =>
            rw [twoOddCycles_adj_none_some] at hadj
            rcases hadj with h0 | hlast
            · exact Or.inr ⟨by omega, by omega⟩
            · exact Or.inl (by omega)
          | some p =>
            rcases p with ⟨b, j⟩
            rw [twoOddCycles_adj_some_some] at hadj
            rcases hadj with ⟨rfl, hstep⟩
            rcases ih j hv with h1 | ⟨hd, h2⟩
            · exact Or.inl (by omega)
            · exact Or.inr ⟨by omega, by omega⟩
    refine ⟨⟨k - 1, by omega⟩, fun hmem ↦ ?_⟩
    have hbound := hinv (k - 1) ⟨k - 1, by omega⟩ (P.informed_mono s (by omega) hmem)
    dsimp only at hbound
    omega

/-- Distance bound in cycle `false` starting from `some (false, k)`: in any protocol,
every informed vertex at round `r < k` lies in cycle `false` at index distance `≤ r` from `k`. -/
private theorem informed_false_bound_from_k {k : ℕ} (hk : 1 ≤ k)
    (P : BroadcastProtocol (twoOddCycles k)) :
    ∀ r : ℕ, r < k → ∀ u ∈ P.informed (some (false, ⟨k, by omega⟩)) r,
      ∃ i : Fin (2 * k), u = some (false, i) ∧ i.val + r ≥ k ∧ i.val ≤ k + r := by
  intro r
  induction r with
  | zero =>
    intro _ u hu
    rw [BroadcastProtocol.informed_zero, Set.mem_singleton_iff] at hu
    exact ⟨⟨k, by omega⟩, hu, by dsimp; omega, by dsimp; omega⟩
  | succ r ih =>
    intro hr u hu
    rw [BroadcastProtocol.mem_informed_succ] at hu
    rcases hu with hprev | ⟨v, hv, hcall⟩
    · rcases ih (by omega) u hprev with ⟨i, rfl, h1, h2⟩
      exact ⟨i, rfl, by omega, by omega⟩
    · rcases ih (by omega) v hv with ⟨i, rfl, h1, h2⟩
      have hadj := P.adj_of_call r _ _ hcall
      cases u with
      | none =>
        rw [twoOddCycles_adj_some_none] at hadj
        omega
      | some p =>
        rcases p with ⟨b, j⟩
        rw [twoOddCycles_adj_some_some] at hadj
        rcases hadj with ⟨rfl, hstep⟩
        exact ⟨j, rfl, by omega, by omega⟩

/-- Exact general broadcast time `b(G_k) = 2k + 1` for every `k ≥ 1`. -/
theorem broadcastTime_twoOddCycles (k : ℕ) (hk : 1 ≤ k) :
    broadcastTime (twoOddCycles k) = (2 * k + 1 : ℕ) := by
  refine le_antisymm (broadcastTime_twoOddCycles_le k hk) ?_
  by_contra hlt
  push Not at hlt
  have hle : broadcastTime (twoOddCycles k) ≤ (2 * k : ℕ) := by
    cases hv : broadcastTime (twoOddCycles k) with
    | top => rw [hv] at hlt; exact absurd hlt (not_lt_of_ge le_top)
    | coe m =>
      rw [hv] at hlt
      exact_mod_cast Nat.le_of_lt_succ (Nat.cast_lt.mp hlt)
  obtain ⟨P, hP⟩ := (broadcastTime_le_iff.mp hle) (some (false, ⟨k, by omega⟩))
  have hclear : ∀ i : Fin (2 * k),
      some (true, i) ∉ P.informed (some (false, ⟨k, by omega⟩)) k := by
    intro i hi
    have hi' : some (true, i) ∈ P.informed (some (false, ⟨k, by omega⟩)) ((k - 1) + 1) :=
      P.informed_mono _ (by omega) hi
    rw [BroadcastProtocol.mem_informed_succ] at hi'
    rcases hi' with hprev | ⟨v, hv, hcall⟩
    · rcases informed_false_bound_from_k hk P (k - 1) (by omega) _ hprev with ⟨_, heq, _, _⟩
      cases heq
    · rcases informed_false_bound_from_k hk P (k - 1) (by omega) v hv with ⟨_, rfl, _, _⟩
      have hadj := P.adj_of_call _ _ _ hcall
      rw [twoOddCycles_adj_some_some] at hadj
      cases hadj.1
  obtain ⟨i, hi⟩ := exists_uninformed_true_of_none_informed hk P _ hclear
  have hmem : some (true, i) ∈ P.informed (some (false, ⟨k, by omega⟩)) (k + k) := by
    have := P.informed_mono (some (false, ⟨k, by omega⟩)) (show 2 * k ≤ k + k by omega)
    exact this (hP ▸ Set.mem_univ _)
  exact hi hmem

/-- Helper for the lower bound on `b_fa(G_k)`: assuming `L.list none` starts with
`some (false, 0)`, broadcasting from the antipodal vertex `w = some (false, k)` does not
complete in `2k + 1` rounds. -/
private theorem not_informed_twoOddCycles_of_head_false_zero {k : ℕ} (hk : 1 ≤ k)
    (L : UniversalListScheme (twoOddCycles k)) {rest : List (TwoOddCyclesVert k)}
    (hhead : L.list none = some (false, ⟨0, by omega⟩) :: rest) :
    L.informed (some (false, ⟨k, by omega⟩)) (2 * k + 1) ≠ Set.univ := by
  let w : TwoOddCyclesVert k := some (false, ⟨k, by omega⟩)
  let u₀ : TwoOddCyclesVert k := some (false, ⟨0, by omega⟩)
  let P : BroadcastProtocol (twoOddCycles k) := L.toBroadcastProtocol w
  have hclear_k : ∀ i : Fin (2 * k), some (true, i) ∉ L.informed w k := by
    intro i hi
    have hi' : some (true, i) ∈ P.informed w ((k - 1) + 1) := by
      have : some (true, i) ∈ P.informed w k := by simpa [P] using hi
      exact P.informed_mono w (by omega) this
    rw [BroadcastProtocol.mem_informed_succ] at hi'
    rcases hi' with hprev | ⟨v, hv, hcall⟩
    · rcases informed_false_bound_from_k hk P (k - 1) (by omega) _ hprev with ⟨_, heq, _, _⟩
      cases heq
    · rcases informed_false_bound_from_k hk P (k - 1) (by omega) v hv with ⟨_, rfl, _, _⟩
      have hadj := P.adj_of_call _ _ _ hcall
      rw [twoOddCycles_adj_some_some] at hadj
      cases hadj.1
  have hclear_k1 : ∀ i : Fin (2 * k), some (true, i) ∉ L.informed w (k + 1) := by
    let wPlus : TwoOddCyclesVert k :=
      if h : k + 1 < 2 * k then some (false, ⟨k + 1, h⟩) else none
    by_cases hw_calls_plus : firstUninformed {w} (L.list w) = some wPlus
    · -- Case B: `w` calls `wPlus` at round 1, so `u₀ ∉ I_k`.
      have hI1 : L.informed w 1 ⊆ {w, wPlus} := by
        intro x hx
        rw [UniversalListScheme.mem_informed_succ, UniversalListScheme.informed_zero] at hx
        rcases hx with rfl | ⟨v, hv, hcall⟩
        · exact Set.mem_insert _ _
        · rw [Set.mem_singleton_iff] at hv
          subst hv
          rw [hw_calls_plus] at hcall
          cases hcall
          exact Set.mem_insert_of_mem _ rfl
      have hdist_u0 : ∀ d : ℕ, d < k →
          ∀ i : Fin (2 * k), some (false, i) ∈ L.informed w (1 + d) → k ≤ i.val + d := by
        intro d
        induction d with
        | zero =>
          intro _ i hi
          have hmem := hI1 hi
          rcases hmem with heq | heq
          · simp only [w, Option.some.injEq, Prod.mk.injEq, true_and] at heq
            have := congrArg Fin.val heq
            dsimp at this; omega
          · by_cases hk1 : k + 1 < 2 * k
            · simp only [wPlus, hk1, ↓reduceDIte, Set.mem_singleton_iff, Option.some.injEq,
                Prod.mk.injEq, true_and] at heq
              have := congrArg Fin.val heq
              dsimp at this; omega
            · simp only [wPlus, hk1, ↓reduceDIte, Set.mem_singleton_iff] at heq
              cases heq
        | succ d ih =>
          intro hd i hi
          have hi' : some (false, i) ∈ L.informed w ((1 + d) + 1) :=
            L.informed_mono w (by omega) hi
          rw [UniversalListScheme.mem_informed_succ] at hi'
          rcases hi' with hprev | ⟨v, hv, hcall⟩
          · have := ih (by omega) i hprev; omega
          · have hvP : v ∈ P.informed w (1 + d) := by simpa [P] using hv
            rcases informed_false_bound_from_k hk P (1 + d) (by omega) v hvP with
              ⟨j, rfl, _, _⟩
            have hadj := L.adj_of_mem _ _ (mem_and_notMem_of_firstUninformed_eq_some hcall).1
            rw [twoOddCycles_adj_some_some] at hadj
            have := ih (by omega) j hv
            omega
      have hu0_not : u₀ ∉ L.informed w k := by
        intro hu0
        have hu0' : some (false, ⟨0, by omega⟩) ∈ L.informed w (1 + (k - 1)) :=
          L.informed_mono w (by omega) hu0
        have h := hdist_u0 (k - 1) (by omega) ⟨0, by omega⟩ hu0'
        dsimp at h
        omega
      intro i hi
      rw [UniversalListScheme.mem_informed_succ] at hi
      rcases hi with hprev | ⟨v, hv, hcall⟩
      · exact hclear_k i hprev
      · have hadj := L.adj_of_mem v _ (mem_and_notMem_of_firstUninformed_eq_some hcall).1
        cases v with
        | none =>
          rw [hhead, firstUninformed_cons_of_notMem hu0_not] at hcall
          simp only [u₀] at hcall
          cases hcall
        | some p =>
          rcases p with ⟨b, j⟩
          rw [twoOddCycles_adj_some_some] at hadj
          rcases hadj with ⟨rfl, _⟩
          exact hclear_k j hv
    · -- Case A: `w` does NOT call `wPlus` at round 1, so `none ∉ I_k`.
      have hI1_sub : ∀ x ∈ L.informed w 1, ∃ i : Fin (2 * k),
          x = some (false, i) ∧ k - 1 ≤ i.val ∧ i.val ≤ k := by
        intro x hx
        rw [UniversalListScheme.mem_informed_succ, UniversalListScheme.informed_zero] at hx
        rcases hx with rfl | ⟨v, hv, hcall⟩
        · exact ⟨⟨k, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
        · rw [Set.mem_singleton_iff] at hv
          subst hv
          have hne_plus : x ≠ wPlus := fun h ↦ hw_calls_plus (h ▸ hcall)
          have hadj := L.adj_of_mem w x (mem_and_notMem_of_firstUninformed_eq_some hcall).1
          cases x with
          | none =>
            rw [twoOddCycles_adj_some_none] at hadj
            dsimp only at hadj
            have hk1 : ¬ (k + 1 < 2 * k) := by omega
            exact absurd (by simp [wPlus, hk1]) hne_plus
          | some p =>
            rcases p with ⟨b, i⟩
            rw [twoOddCycles_adj_some_some] at hadj
            dsimp only at hadj
            rcases hadj with ⟨rfl, hstep⟩
            rcases hstep with hup | hdn
            · exfalso
              have hk1 : k + 1 < 2 * k := by omega
              have hxeq : some (false, i) = wPlus := by
                simp only [wPlus, hk1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, true_and]
                ext; dsimp; omega
              exact hne_plus hxeq
            · exact ⟨i, rfl, by omega, by omega⟩
      have hbound_A : ∀ d : ℕ, d < k → ∀ x ∈ L.informed w (1 + d),
          ∃ i : Fin (2 * k), x = some (false, i) ∧ k - 1 ≤ i.val + d ∧ i.val ≤ k + d := by
        intro d
        induction d with
        | zero =>
          intro _ x hx
          rcases hI1_sub x hx with ⟨i, rfl, h1, h2⟩
          exact ⟨i, rfl, by omega, by omega⟩
        | succ d ih =>
          intro hd x hx
          have hx' : x ∈ L.informed w ((1 + d) + 1) := L.informed_mono w (by omega) hx
          rw [UniversalListScheme.mem_informed_succ] at hx'
          rcases hx' with hprev | ⟨v, hv, hcall⟩
          · rcases ih (by omega) x hprev with ⟨i, rfl, h1, h2⟩
            exact ⟨i, rfl, by omega, by omega⟩
          · rcases ih (by omega) v hv with ⟨j, rfl, h1, h2⟩
            have hadj := L.adj_of_mem _ x (mem_and_notMem_of_firstUninformed_eq_some hcall).1
            cases x with
            | none =>
              rw [twoOddCycles_adj_some_none] at hadj
              omega
            | some p =>
              rcases p with ⟨b, i⟩
              rw [twoOddCycles_adj_some_some] at hadj
              rcases hadj with ⟨rfl, hstep⟩
              exact ⟨i, rfl, by omega, by omega⟩
      have hnone_not : none ∉ L.informed w k := by
        intro hnone
        have hnone' : none ∈ L.informed w (1 + (k - 1)) := L.informed_mono w (by omega) hnone
        rcases hbound_A (k - 1) (by omega) none hnone' with ⟨_, heq, _, _⟩
        cases heq
      intro i hi
      rw [UniversalListScheme.mem_informed_succ] at hi
      rcases hi with hprev | ⟨v, hv, hcall⟩
      · exact hclear_k i hprev
      · have hadj := L.adj_of_mem v _ (mem_and_notMem_of_firstUninformed_eq_some hcall).1
        cases v with
        | none => exact hnone_not hv
        | some p =>
          rcases p with ⟨b, j⟩
          rw [twoOddCycles_adj_some_some] at hadj
          rcases hadj with ⟨rfl, _⟩
          exact hclear_k j hv
  have hclear_P : ∀ i : Fin (2 * k), some (true, i) ∉ P.informed w (k + 1) := by
    intro i
    simpa [P] using hclear_k1 i
  obtain ⟨i, hi⟩ := exists_uninformed_true_of_none_informed hk P w hclear_P
  intro huniv
  have hmem : some (true, i) ∈ P.informed w (k + 1 + k) := by
    have hle : 2 * k + 1 ≤ k + 1 + k := by omega
    have hu : some (true, i) ∈ P.informed w (2 * k + 1) := by
      rw [L.informed_toBroadcastProtocol, huniv]
      exact Set.mem_univ _
    exact P.informed_mono w hle hu
  exact hi hmem

/-- Lower bound `2k + 2 ≤ b_fa(G_k)` for every `k ≥ 1`. -/
theorem two_mul_add_two_le_faBroadcastTime_twoOddCycles (k : ℕ) (hk : 1 ≤ k) :
    ((2 * k + 2 : ℕ) : ℕ∞) ≤ faBroadcastTime (twoOddCycles k) := by
  by_contra hlt
  push Not at hlt
  have hle : faBroadcastTime (twoOddCycles k) ≤ (2 * k + 1 : ℕ) := by
    cases hv : faBroadcastTime (twoOddCycles k) with
    | top => rw [hv] at hlt; exact absurd hlt (not_lt_of_ge le_top)
    | coe m =>
      rw [hv] at hlt
      exact_mod_cast Nat.le_of_lt_succ (Nat.cast_lt.mp hlt)
  obtain ⟨L, hL⟩ := faBroadcastTime_le_iff.mp hle
  cases hlist : L.list none with
  | nil =>
    have h1 : L.informed none (2 * k + 1) = {none} := by
      have hconst : ∀ r, L.informed none r = {none} := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          ext x
          rw [UniversalListScheme.mem_informed_succ, ih]
          simp only [Set.mem_singleton_iff, or_iff_left_iff_imp]
          rintro ⟨v, rfl, hcall⟩
          simp [hlist] at hcall
      exact hconst _
    have hmem : some (false, ⟨0, by omega⟩) ∈ ({none} : Set (TwoOddCyclesVert k)) := by
      rw [← h1, hL none]
      exact Set.mem_univ _
    cases hmem
  | cons u rest =>
    have hadj : (twoOddCycles k).Adj none u := L.adj_of_mem none u (by simp [hlist])
    cases u with
    | none => exact (twoOddCycles k).loopless.irrefl none hadj
    | some p =>
      rcases p with ⟨b, i⟩
      rw [twoOddCycles_adj_none_some] at hadj
      let e₁ : twoOddCycles k ≃g twoOddCycles k :=
        if b then swapSideIso k else SimpleGraph.Iso.refl
      let L₁ := L.mapIso e₁
      have hL₁ : ∀ s, L₁.informed s (2 * k + 1) = Set.univ := fun s ↦ by
        have hs : s = e₁ (e₁.symm s) := (e₁.apply_symm_apply s).symm
        rw [hs, UniversalListScheme.informed_mapIso, hL, Set.image_univ, e₁.surjective.range_eq]
      have hlist₁ : L₁.list none = some (false, i) :: rest.map e₁ := by
        have hsymm : e₁.symm none = none := by cases b <;> rfl
        have heval : e₁ (some (b, i)) = some (false, i) := by cases b <;> rfl
        simp [L₁, hsymm, hlist, heval]
      rcases hadj with hi0 | hilast
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq] at hlist₁
        exact not_informed_twoOddCycles_of_head_false_zero hk L₁ hlist₁
          (hL₁ (some (false, ⟨k, by omega⟩)))
      · let e₂ := flipCycleIso k false
        let L₂ := L₁.mapIso e₂
        have hL₂ : ∀ s, L₂.informed s (2 * k + 1) = Set.univ := fun s ↦ by
          have hs : s = e₂ (e₂.symm s) := (e₂.apply_symm_apply s).symm
          rw [hs, UniversalListScheme.informed_mapIso, hL₁, Set.image_univ, e₂.surjective.range_eq]
        have hlist₂ : L₂.list none = some (false, ⟨0, by omega⟩) :: (rest.map e₁).map e₂ := by
          have hsymm : e₂.symm none = none := rfl
          have heval : e₂ (some (false, i)) = some (false, ⟨0, by omega⟩) := by
            simp only [e₂, flipCycleIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq, true_and]
            ext; dsimp; omega
          simp [L₂, hsymm, hlist₁, heval]
        exact not_informed_twoOddCycles_of_head_false_zero hk L₂ hlist₂
          (hL₂ (some (false, ⟨k, by omega⟩)))

/-- Strict separation `b(G_k) < b_fa(G_k)` for every `k ≥ 1`. -/
theorem broadcastTime_lt_faBroadcastTime_twoOddCycles (k : ℕ) (hk : 1 ≤ k) :
    broadcastTime (twoOddCycles k) < faBroadcastTime (twoOddCycles k) := by
  rw [broadcastTime_twoOddCycles k hk]
  refine lt_of_lt_of_le ?_ (two_mul_add_two_le_faBroadcastTime_twoOddCycles k hk)
  exact_mod_cast Nat.lt_succ_self (2 * k + 1)

/-- **Proposition 2:** There is an infinite family of finite graphs
(one of order `4k + 1` for every `k ≥ 1`, hence pairwise non-isomorphic) such that for every
graph `G` in the family, `b_fa(G) > b(G)`. -/
theorem exists_infinite_family_broadcastTime_lt_faBroadcastTime :
    ∀ k : ℕ, 1 ≤ k →
      ∃ G : SimpleGraph (Fin (4 * k + 1)), broadcastTime G < faBroadcastTime G := by
  intro k hk
  let e : TwoOddCyclesVert k ≃ Fin (4 * k + 1) :=
    Fintype.equivFinOfCardEq (card_twoOddCyclesVert k)
  let G : SimpleGraph (Fin (4 * k + 1)) := SimpleGraph.comap e.symm (twoOddCycles k)
  let iso : twoOddCycles k ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp [G] }
  refine ⟨G, ?_⟩
  rw [broadcastTime_congr iso, faBroadcastTime_congr iso]
  exact broadcastTime_lt_faBroadcastTime_twoOddCycles k hk

end PropositionTwo

end Papers.arxiv_2503_04511

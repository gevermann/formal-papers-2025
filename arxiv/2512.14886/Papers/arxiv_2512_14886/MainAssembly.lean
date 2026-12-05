module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Huang, Ying Ying Ye, "Chordal signed
   graphs and signed bigraphs", arXiv:2512.14886, https://arxiv.org/abs/2512.14886. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14886.Forbidden
public import Papers.arxiv_2512_14886.Separators

import Papers.arxiv_2512_14886.ForbiddenBip
import Papers.arxiv_2512_14886.ForbiddenProps
import Papers.arxiv_2512_14886.TadpoleBridge
import Papers.arxiv_2512_14886.TadpoleCombinators
import Papers.arxiv_2512_14886.TadpoleExtend
import Mathlib.Tactic.FinCases

/-!
# Separator Assembly of Induced Tadpoles

Formalizes the Section 5 tadpole-pair assembly of Huang and Ye (`arXiv:2512.14886`, lines
2517–2663):
- `contradiction_of_tadpoles_across_separator`: assembling two induced tadpoles `(s₁, φ₁)` and
  `(s₂, φ₂)` meeting a minimal separator `S` solely at their ends yields a contradiction under
  `IsCalFFree`.
-/

public section

namespace Papers.arxiv_2512_14886

open SimpleGraph SimpleGraph.SignedSimpleGraph

section SeparatorAssembly

private lemma exists_shortest_component_walk {V : Type*} {G : SignedSimpleGraph V} {H : Set V}
    (hconn : (G.toSimpleGraph.induce H).Connected) {x : V} {s : TadpoleShape}
    {φ : TadpoleVert s → V} (hx_ex : ∃ u ∈ H, G.Adj x u)
    (hφ_H : ∀ w : TadpoleVert s, w ≠ tadpoleEnd s → φ w ∈ H)
    (hH_not_end : φ (tadpoleEnd s) ∉ H)
    (hno_hit_u : ∀ u ∈ H, G.Adj x u → ∀ w : TadpoleVert s, u ≠ φ w) :
    ∃ (r : ℕ) (_ : 1 ≤ r) (p : Fin r → V),
      (∀ i : Fin r, p i ∈ H) ∧ Function.Injective p ∧
      (∀ (i : Fin r) (w : TadpoleVert s), p i ≠ φ w) ∧
      (∀ (i : Fin r) (hi : i.val + 1 < r), G.Adj (p i) (p ⟨i.val + 1, hi⟩)) ∧
      (∀ i j : Fin r, i.val + 1 < j.val → ¬ G.Adj (p i) (p j)) ∧
      G.Adj x (p ⟨0, by omega⟩) ∧ (∀ i : Fin r, 0 < i.val → ¬ G.Adj x (p i)) ∧
      (∃ w : TadpoleVert s, w ≠ tadpoleEnd s ∧ G.Adj (p ⟨r - 1, by omega⟩) (φ w)) ∧
      (∀ (i : Fin r) (w : TadpoleVert s),
        i.val < r - 1 → w ≠ tadpoleEnd s → ¬ G.Adj (p i) (φ w)) := by
  classical
  obtain ⟨u₀, hu₀H, hxu₀⟩ := hx_ex
  have hex : ∃ (a b : H) (q : (G.toSimpleGraph.induce H).Walk a b), G.Adj x a.1 ∧
      (∀ v ∈ q.support, v.1 ∉ Set.range φ) ∧ (∃ w ≠ tadpoleEnd s, G.Adj b.1 (φ w)) := by
    obtain ⟨q₀⟩ := hconn.preconnected ⟨u₀, hu₀H⟩ ⟨φ (tadpoleY s), hφ_H _ (tadpoleY_ne_end s)⟩
    have hex_hit : ∃ k ≤ q₀.length, (q₀.getVert k).1 ∈ Set.range φ :=
      ⟨q₀.length, le_rfl, ⟨tadpoleY s, by rw [Walk.getVert_length]⟩⟩
    let k₀ := Nat.find hex_hit; have hk₀ := Nat.find_spec hex_hit
    obtain ⟨w₀, hw₀⟩ := hk₀.2; have hk₀_le : k₀ ≤ q₀.length := hk₀.1
    have hw₀_ne : w₀ ≠ tadpoleEnd s := fun heq ↦ hH_not_end (heq ▸ hw₀ ▸ (q₀.getVert k₀).2)
    have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun h0 ↦ hno_hit_u u₀ hu₀H hxu₀ w₀ (by
      change (⟨u₀, hu₀H⟩ : H).1 = φ w₀; rw [← Walk.getVert_zero q₀, ← h0]; exact hw₀.symm)
    have hq₁_len : (q₀.take (k₀ - 1)).length = k₀ - 1 := by
      rw [Walk.take_length, Nat.min_eq_left (by omega)]
    have hst : (G.toSimpleGraph.induce H).Adj (q₀.getVert (k₀ - 1)) (q₀.getVert k₀) := by
      have h := q₀.adj_getVert_succ (i := k₀ - 1) (by omega)
      rwa [show k₀ - 1 + 1 = k₀ by omega] at h
    refine ⟨⟨u₀, hu₀H⟩, q₀.getVert (k₀ - 1), q₀.take (k₀ - 1), hxu₀, fun v hv hm ↦ ?_,
      w₀, hw₀_ne, hw₀ ▸ hst⟩
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    rw [Walk.take_getVert, Nat.min_eq_right (hq₁_len ▸ hi)] at hm
    exact Nat.find_min hex_hit (by omega) ⟨by omega, hm⟩
  obtain ⟨n, q, h0, hn, hmid, hq_inj, hstep, hchord, hno_st, hno_sp⟩ :=
    exists_shortest_walk_to_target (G₀ := G.toSimpleGraph.induce H) Subtype.val
      (fun _ _ ↦ Iff.rfl) hex
  exact ⟨n + 1, Nat.succ_pos n, fun i ↦ (q i).1, fun i ↦ (q i).2,
    fun _ _ h ↦ hq_inj (Subtype.ext h), fun i w heq ↦ hmid i ⟨w, heq.symm⟩, hstep, hchord, h0,
    fun i hi hadj ↦ hno_st i hi hadj, hn, fun i w hi hw hadj ↦ hno_sp i hi ⟨w, hw, hadj⟩⟩

private lemma prepended_rev_tadpole {V : Type*} {G : SignedSimpleGraph V}
    {s₁ s₂ : TadpoleShape} {φ₁ : TadpoleVert s₁ → V} {φ₂ : TadpoleVert s₂ → V}
    (hT₁ : G.MatchesTemplate (tadpoleTemplate s₁) φ₁) (hdisj : ∀ u v, φ₁ u ≠ φ₂ v)
    (hnocross : ∀ u v, u ≠ tadpoleEnd s₁ → v ≠ tadpoleEnd s₂ → ¬ G.Adj (φ₁ u) (φ₂ v))
    (hx₁_no' : ∀ v, v ≠ tadpoleEnd s₂ → ¬ G.Adj (φ₂ v) (φ₁ (tadpoleEnd s₁)))
    {r : ℕ} (hr : 1 ≤ r) (p : Fin r → V) (hp_inj : Function.Injective p)
    (hp_disj₂ : ∀ (i : Fin r) (b : TadpoleVert s₂), p i ≠ φ₂ b)
    (hp_disj₁ : ∀ (i : Fin r) (a : TadpoleVert s₁), p i ≠ φ₁ a)
    (hp_step : ∀ (i : Fin r) (hi : i.val + 1 < r), G.Adj (p i) (p ⟨i.val + 1, hi⟩))
    (hp_chord : ∀ i j : Fin r, i.val + 1 < j.val → ¬ G.Adj (p i) (p j))
    (hx₁p0 : G.Adj (φ₁ (tadpoleEnd s₁)) (p ⟨0, hr⟩))
    (hx₁p_mid : ∀ i : Fin r, 0 < i.val → ¬ G.Adj (φ₁ (tadpoleEnd s₁)) (p i))
    (hp_no₂ : ∀ (i : Fin r) (b : TadpoleVert s₂),
      i.val < r - 1 → b ≠ tadpoleEnd s₂ → ¬ G.Adj (p i) (φ₂ b))
    (hp_no₁ : ∀ (i : Fin r) (a : TadpoleVert s₁),
      a ≠ tadpoleEnd s₁ → ¬ G.Adj (p i) (φ₁ a)) :
    let q := fun i : Fin r ↦ p ⟨r - 1 - i.val, by omega⟩
    let s₁' := prependTadpoleShape s₁ r
    let ψ₁' := prependTadpoleVert s₁ q φ₁
    G.MatchesTemplate (tadpoleTemplate s₁') ψ₁' ∧
    ψ₁' (tadpoleEnd s₁') = p ⟨r - 1, by omega⟩ ∧
    (∀ a b, ψ₁' a ≠ φ₂ b) ∧
    (∀ a b, a ≠ tadpoleEnd s₁' → b ≠ tadpoleEnd s₂ → ¬ G.Adj (ψ₁' a) (φ₂ b)) ∧
    (∀ a : TadpoleVert s₁', (∃ w, ψ₁' a = φ₁ w) ∨ (∃ j : Fin r, ψ₁' a = p j)) := by
  let q : Fin r → V := fun i ↦ p ⟨r - 1 - i.val, by omega⟩
  have hT₁' : G.MatchesTemplate (tadpoleTemplate (prependTadpoleShape s₁ r))
      (prependTadpoleVert s₁ q φ₁) := prepend_path_to_tadpole hT₁ hr q
    (fun i j hij ↦ Fin.ext (by have := congrArg Fin.val (hp_inj hij); dsimp at this; omega))
    (fun i a ↦ hp_disj₁ _ a)
    (fun i hi ↦ by
      dsimp only [q]
      exact (show (⟨r - 1 - (i.val + 1) + 1, by omega⟩ : Fin r) = ⟨r - 1 - i.val, by omega⟩
        from Fin.ext (by dsimp; omega)) ▸
          (hp_step ⟨r - 1 - (i.val + 1), by omega⟩ (by dsimp; omega)).symm)
    (fun i j hij had ↦ hp_chord ⟨r - 1 - j.val, by omega⟩ ⟨r - 1 - i.val, by omega⟩
      (by dsimp; omega) had.symm)
    (by simpa [q, show r - 1 - (r - 1) = 0 by omega] using hx₁p0.symm)
    (fun i a hne had ↦ by
      by_cases ha : a = tadpoleEnd s₁
      · subst ha; have hi_ne : i.val ≠ r - 1 := fun h ↦ hne ⟨h, rfl⟩
        exact hx₁p_mid ⟨r - 1 - i.val, by omega⟩ (by dsimp; have := i.isLt; omega) had.symm
      · exact hp_no₁ _ a ha had)
  have hmem : ∀ a : TadpoleVert (prependTadpoleShape s₁ r),
      (∃ w, prependTadpoleVert s₁ q φ₁ a = φ₁ w) ∨
      (∃ j : Fin r, prependTadpoleVert s₁ q φ₁ a = p j) := fun a ↦
    ((mem_range_prependTadpoleVert s₁ q φ₁ _).mp ⟨a, rfl⟩).elim
      (fun ⟨i, hi⟩ ↦ .inr ⟨⟨r - 1 - i.val, by omega⟩, hi.symm⟩) fun ⟨w, hw⟩ ↦ .inl ⟨w, hw.symm⟩
  refine ⟨hT₁', by simpa [q] using prependTadpoleVert_end_of_pos s₁ hr q φ₁, fun a b ↦ ?_,
    fun a b ha hb ↦ ?_, hmem⟩
  · rcases hmem a with ⟨w, hw⟩ | ⟨j, hj⟩
    exacts [hw ▸ hdisj w b, hj ▸ hp_disj₂ j b]
  · rcases a with c | i
    · rw [prependTadpoleVert_inl]
      exact hnocross (.inl c) b (by rw [tadpoleEnd_def]; simp) hb
    · by_cases hi : i.val < r
      · rw [prependTadpoleVert_inr_lt s₁ q φ₁ i hi]
        have hi0 : 0 < i.val := Nat.pos_of_ne_zero fun h0 ↦
          ha (by rw [tadpoleEnd_def]; exact congrArg Sum.inr (Fin.ext h0))
        exact hp_no₂ ⟨r - 1 - i.val, by omega⟩ b (by dsimp; omega) hb
      · have his : i.val - r < s₁.len := by
          have h1 := i.isLt; have h2 := prependTadpoleShape_len s₁ r; omega
        rw [prependTadpoleVert_inr_ge s₁ q φ₁ i (by omega) his]
        by_cases hwe : (Sum.inr ⟨i.val - r, his⟩ : TadpoleVert s₁) = tadpoleEnd s₁
        · rw [hwe]; exact fun had ↦ hx₁_no' b hb had.symm
        · exact hnocross _ b hwe hb

private lemma cons_bridge_props {V W : Type*} {G : SignedSimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    (p : Fin r → V) (φ : W → V) (e : W) {x : V}
    (hp_inj : Function.Injective p) (hp_disj : ∀ (i : Fin r) (w : W), p i ≠ φ w)
    (hx_ne_p : ∀ i : Fin r, x ≠ p i) (hx_disj : ∀ w : W, x ≠ φ w)
    (hp_step : ∀ (i : Fin r) (hi : i.val + 1 < r), G.Adj (p i) (p ⟨i.val + 1, hi⟩))
    (hp_chord : ∀ i j : Fin r, i.val + 1 < j.val → ¬ G.Adj (p i) (p j))
    (hxp0 : G.Adj x (p ⟨0, hr⟩)) (hxp_mid : ∀ i : Fin r, 0 < i.val → ¬ G.Adj x (p i))
    (hp_no : ∀ (i : Fin r) (w : W), i.val < r - 1 → w ≠ e → ¬ G.Adj (p i) (φ w))
    (hx_no : ∀ w : W, w ≠ e → ¬ G.Adj x (φ w)) :
    let P : Fin (r + 1) → V := Fin.cases x p
    Function.Injective P ∧ (∀ (i : Fin (r + 1)) (w : W), P i ≠ φ w) ∧
    (∀ (i : Fin (r + 1)) (hi : i.val + 1 < r + 1), G.Adj (P i) (P ⟨i.val + 1, hi⟩)) ∧
    (∀ i j : Fin (r + 1), i.val + 1 < j.val → ¬ G.Adj (P i) (P j)) ∧
    (∀ (i : Fin (r + 1)) (w : W), i.val < r → w ≠ e → ¬ G.Adj (P i) (φ w)) := by
  refine ⟨fun i j hij ↦ ?_, fun i w ↦ ?_, fun i hi ↦ ?_, fun i j hij ↦ ?_, fun i w hi hw ↦ ?_⟩
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    exacts [rfl, absurd hij (hx_ne_p j'), absurd hij.symm (hx_ne_p i'),
      congrArg Fin.succ (hp_inj hij)]
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    exacts [hx_disj w, hp_disj i' w]
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · exact hxp0
    · exact hp_step i' (by dsimp at hi ⊢; omega)
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    exacts [by simp at hij, hxp_mid j' (by simp at hij; omega), by simp at hij,
      hp_chord i' j' (by simp at hij; omega)]
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    exacts [hx_no w hw, hp_no i' w (by simp at hi; omega) hw]

private lemma bridge_prefix_contra {V : Type*} {G : SignedSimpleGraph V} (hF : IsCalFFree G)
    {A B S H₁ H₂ : Set V} (hAB : G.IsSignedBigraphWith A B) (huniv : A ∪ B = Set.univ)
    (hsep : MinimallySeparates G S H₁ H₂) {s₁ s₂ : TadpoleShape}
    {φ₁ : TadpoleVert s₁ → V} {φ₂ : TadpoleVert s₂ → V}
    (hT₁ : G.MatchesTemplate (tadpoleTemplate s₁) φ₁)
    (hT₂ : G.MatchesTemplate (tadpoleTemplate s₂) φ₂)
    (hφ₁_H₁ : ∀ u, u ≠ tadpoleEnd s₁ → φ₁ u ∈ H₁)
    (_hφ₂_H₂ : ∀ v, v ≠ tadpoleEnd s₂ → φ₂ v ∈ H₂)
    (hx₁S : φ₁ (tadpoleEnd s₁) ∈ S) (_hx₂S : φ₂ (tadpoleEnd s₂) ∈ S)
    (hdisj : ∀ u v, φ₁ u ≠ φ₂ v)
    (hnocross : ∀ u v, u ≠ tadpoleEnd s₁ → v ≠ tadpoleEnd s₂ → ¬ G.Adj (φ₁ u) (φ₂ v))
    (hx₂B : φ₂ (tadpoleEnd s₂) ∈ B)
    (hx₁_no : ∀ v, v ≠ tadpoleEnd s₂ → ¬ G.Adj (φ₁ (tadpoleEnd s₁)) (φ₂ v))
    (hx₂_pos : ∀ u : TadpoleVert s₁, φ₁ u ∈ A → G.PosAdj (φ₂ (tadpoleEnd s₂)) (φ₁ u))
    {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (p : Fin r → V)
    (hpH₂ : ∀ i : Fin r, p i ∈ H₂) (hp_inj : Function.Injective p)
    (hp_disj₂ : ∀ (i : Fin r) (b : TadpoleVert s₂), p i ≠ φ₂ b)
    (hp_step : ∀ (i : Fin r) (hi : i.val + 1 < r), G.Adj (p i) (p ⟨i.val + 1, hi⟩))
    (hp_chord : ∀ i j : Fin r, i.val + 1 < j.val → ¬ G.Adj (p i) (p j))
    (hx₁p0 : G.Adj (φ₁ (tadpoleEnd s₁)) (p ⟨0, hr⟩))
    (hx₁p_mid : ∀ i : Fin r, 0 < i.val → ¬ G.Adj (φ₁ (tadpoleEnd s₁)) (p i))
    (hw_end : TadpoleVert s₂) (hw_ne : hw_end ≠ tadpoleEnd s₂)
    (hpr_w : G.Adj (p ⟨r - 1, by omega⟩) (φ₂ hw_end))
    (hp_no₂ : ∀ (i : Fin r) (b : TadpoleVert s₂),
      i.val < r - 1 → b ≠ tadpoleEnd s₂ → ¬ G.Adj (p i) (φ₂ b))
    (P : Fin (r + k) → V) (hP_inj : Function.Injective P)
    (hP_disj : ∀ (i : Fin (r + k)) (b : TadpoleVert s₂), P i ≠ φ₂ b)
    (hP_step : ∀ (i : Fin (r + k)) (hi : i.val + 1 < r + k), G.Adj (P i) (P ⟨i.val + 1, hi⟩))
    (hP_chord : ∀ i j : Fin (r + k), i.val + 1 < j.val → ¬ G.Adj (P i) (P j))
    (hP0_mem : P ⟨0, by omega⟩ ∈ A) (hP0_pos : G.PosAdj (φ₂ (tadpoleEnd s₂)) (P ⟨0, by omega⟩))
    (hP_no : ∀ (i : Fin (r + k)) (b : TadpoleVert s₂),
      i.val < r + k - 1 → b ≠ tadpoleEnd s₂ → ¬ G.Adj (P i) (φ₂ b))
    (hP_tail : ∀ i : Fin r, P ⟨k + i.val, by omega⟩ = p i) : False := by
  have hp_disj₁ : ∀ (i : Fin r) (a : TadpoleVert s₁), p i ≠ φ₁ a := fun i a heq ↦ by
    by_cases ha : a = tadpoleEnd s₁
    · exact hsep.notMem_S_of_mem_H2 (hpH₂ i) (heq ▸ ha ▸ hx₁S)
    · exact Set.disjoint_left.mp hsep.disjoint (hφ₁_H₁ a ha) (heq ▸ hpH₂ i)
  obtain ⟨hT₁', hend₁', hdisj', hnocross', hmem₁'⟩ := prepended_rev_tadpole hT₁ hdisj hnocross
    (fun v hv had ↦ hx₁_no v hv had.symm) hr p hp_inj hp_disj₂ hp_disj₁ hp_step hp_chord
    hx₁p0 hx₁p_mid hp_no₂ (fun i a ha hadj ↦ hsep.not_adj_between (hφ₁_H₁ a ha) (hpH₂ i) hadj.symm)
  have hhead_p : ∃ h ∈ ({tadpoleW s₂, tadpoleY s₂, tadpoleZ s₂} : Set (TadpoleVert s₂)),
      G.Adj (p ⟨r - 1, by omega⟩) (φ₂ h) := by
    rw [← hend₁']
    refine head_adj_of_adj_nonEnd hF.2.2.2.2.2.2.2.2.1 hT₁' hT₂ ?_ ?_ ?_
    · rw [hend₁']; exact fun ⟨v, hv⟩ ↦ hp_disj₂ ⟨r - 1, by omega⟩ v hv.symm
    · intro a b ha hb; refine ⟨?_, hnocross' a b ha hb⟩
      intro heq; rcases hmem₁' a with ⟨w, hw⟩ | ⟨j, hj⟩
      exacts [hdisj w b (hw.symm.trans heq), hp_disj₂ j b (hj.symm.trans heq)]
    · rw [hend₁']; exact ⟨hw_end, hw_ne, hpr_w⟩
  have hP_part := path_mem_part hAB P (by omega) hP0_mem hP_step
  have hPlast : P ⟨r + k - 1, by omega⟩ = p ⟨r - 1, by omega⟩ :=
    (congrArg P (Fin.ext (by dsimp; omega))).trans (hP_tail ⟨r - 1, by omega⟩)
  have hbridge := chordless_bridge_pos_chords_and_ext hF hAB huniv hT₂ hx₂B (by omega) P
    hP_inj hP_disj hP_step hP_chord hP0_mem hP0_pos hP_no (by convert hhead_p)
  let q := fun i : Fin r ↦ p ⟨r - 1 - i.val, by omega⟩
  let s₁' := prependTadpoleShape s₁ r; let ψ₁' := prependTadpoleVert s₁ q φ₁
  have hp_last_pos : ∀ a : TadpoleVert s₁', ψ₁' a ∈ A → G.PosAdj (ψ₁' a) (φ₂ (tadpoleEnd s₂)) := by
    intro a haA; rcases hmem₁' a with ⟨w, heq⟩ | ⟨j, heq⟩
    · dsimp only [ψ₁'] at haA ⊢; rw [heq] at haA ⊢; exact (hx₂_pos w haA).symm
    · dsimp only [ψ₁'] at haA ⊢; rw [heq] at haA ⊢
      have heven : (k + j.val) % 2 = 0 := by
        by_contra hodd
        exact Set.disjoint_left.mp hAB.disjoint haA
          (hP_tail j ▸ (hP_part (k + j.val) (by omega)).2 (by omega))
      exact hP_tail j ▸ (hbridge.1 ⟨k + j.val, by omega⟩ heven).symm
  rcases Set.eq_univ_iff_forall.mp huniv (p ⟨r - 1, by omega⟩) with hpA | hpB
  · exact contra_of_complete_except_w hF hAB true hT₁' hT₂ (by rw [hend₁']; exact hpA) hx₂B hdisj'
      hnocross' (fun b hbB ↦ let h := hbridge.2 b (by rw [hPlast]; exact .inl ⟨hpA, hbB⟩)
        ⟨by rw [hend₁', ← hPlast]; exact h.1, fun hnw ↦ by rw [hend₁', ← hPlast]; exact h.2 hnw⟩)
      (fun a haA ↦ let hp := hp_last_pos a haA; ⟨hp.adj, fun _ ↦ hp⟩)
  · exact contra_of_complete_except_w hF hAB.symm false hT₁' hT₂ (by rw [hend₁']; exact hpB) hx₂B
      hdisj' hnocross' (fun b hbA ↦ let h := hbridge.2 b (by rw [hPlast]; exact .inr ⟨hpB, hbA⟩)
        ⟨by rw [hend₁', ← hPlast]; exact h.1, fun hnw ↦ by rw [hend₁', ← hPlast]; exact h.2 hnw⟩)
      (fun a haA ↦ let hp := hp_last_pos a haA; ⟨hp.adj, fun _ ↦ hp⟩)

private lemma case_opp_asym {V : Type*} {G : SignedSimpleGraph V} (hF : IsCalFFree G)
    {X Y S H₁ H₂ : Set V} (hXY : G.IsSignedBigraphWith X Y) (huniv : X ∪ Y = Set.univ)
    (hsep : MinimallySeparates G S H₁ H₂) {s₁ s₂ : TadpoleShape}
    {φ₁ : TadpoleVert s₁ → V} {φ₂ : TadpoleVert s₂ → V}
    (hT₁ : G.MatchesTemplate (tadpoleTemplate s₁) φ₁)
    (hT₂ : G.MatchesTemplate (tadpoleTemplate s₂) φ₂)
    (hφ₁_H₁ : ∀ u, u ≠ tadpoleEnd s₁ → φ₁ u ∈ H₁)
    (hφ₂_H₂ : ∀ v, v ≠ tadpoleEnd s₂ → φ₂ v ∈ H₂)
    (hx₁S : φ₁ (tadpoleEnd s₁) ∈ S) (hx₂S : φ₂ (tadpoleEnd s₂) ∈ S)
    (hx₁X : φ₁ (tadpoleEnd s₁) ∈ X) (hx₂Y : φ₂ (tadpoleEnd s₂) ∈ Y)
    (hxx_pos : G.PosAdj (φ₁ (tadpoleEnd s₁)) (φ₂ (tadpoleEnd s₂)))
    (hx₁_no : ∀ v, v ≠ tadpoleEnd s₂ → ¬ G.Adj (φ₁ (tadpoleEnd s₁)) (φ₂ v))
    (hx₂_ex : ∃ u, u ≠ tadpoleEnd s₁ ∧ G.Adj (φ₂ (tadpoleEnd s₂)) (φ₁ u)) : False := by
  obtain ⟨hdisj, hnocross⟩ :=
    tadpole_sep_disj_nocross hsep hφ₁_H₁ hφ₂_H₂ hx₁S hx₂S hxx_pos.ne
  have hx₂_pos := complete_pos_of_adj_nonEnd hF hXY.symm (Set.union_comm X Y ▸ huniv) hT₂ hT₁
    (fun a b ↦ (hdisj b a).symm) (fun a b ha hb h ↦ hnocross b a hb ha h.symm)
    (fun a ha h ↦ hx₁_no a ha h.symm) hx₂Y (.inl hxx_pos.adj) hx₂_ex (fun _ ↦ hxx_pos.symm)
  obtain ⟨r, hr1, p, hpH₂, hp_inj, hp_disj₂, hp_step, hp_chord, hx₁p0, hx₁p_mid,
    ⟨w_end, hw_ne, hpr_w⟩, hp_no_cross₂⟩ := exists_shortest_component_walk hsep.connected_right
    (hsep.adj_of_mem hx₁S).2 hφ₂_H₂ (fun h ↦ hsep.notMem_S_of_mem_H2 h hx₂S)
    fun u huH₂ hxu v heq ↦ if hv : v = tadpoleEnd s₂ then
      hsep.notMem_S_of_mem_H2 huH₂ (heq ▸ hv ▸ hx₂S) else hx₁_no v hv (heq ▸ hxu)
  have hp_disj₁ : ∀ (i : Fin r) (a : TadpoleVert s₁), p i ≠ φ₁ a := fun i a heq ↦
    if ha : a = tadpoleEnd s₁ then hsep.notMem_S_of_mem_H2 (hpH₂ i) (heq ▸ ha ▸ hx₁S)
    else Set.disjoint_left.mp hsep.disjoint (hφ₁_H₁ a ha) (heq ▸ hpH₂ i)
  let P : Fin (r + 1) → V := Fin.cases (φ₁ (tadpoleEnd s₁)) p
  obtain ⟨hPinj, hPdisj, hPstep, hPchord, hPno⟩ := cons_bridge_props hr1 p φ₂ (tadpoleEnd s₂)
    hp_inj hp_disj₂ (fun i ↦ (hp_disj₁ i _).symm) (hdisj _) hp_step hp_chord hx₁p0 hx₁p_mid
    hp_no_cross₂ hx₁_no
  exact bridge_prefix_contra hF hXY huniv hsep hT₁ hT₂ hφ₁_H₁ hφ₂_H₂ hx₁S hx₂S hdisj hnocross
    hx₂Y hx₁_no hx₂_pos le_rfl hr1 p hpH₂ hp_inj hp_disj₂ hp_step hp_chord hx₁p0 hx₁p_mid w_end
    hw_ne hpr_w hp_no_cross₂ P hPinj hPdisj hPstep hPchord hx₁X hxx_pos.symm hPno
    fun i ↦ by
      rw [show (⟨1 + i.val, by omega⟩ : Fin (r + 1)) = i.succ from Fin.ext (by dsimp; omega)]
      simp [P]

private lemma case_same_one {V : Type*} {G : SignedSimpleGraph V} (hF : IsCalFFree G)
    {X Y S H₁ H₂ : Set V} (hXY : G.IsSignedBigraphWith X Y) (huniv : X ∪ Y = Set.univ)
    (hsep : MinimallySeparates G S H₁ H₂) {s₁ s₂ : TadpoleShape}
    {φ₁ : TadpoleVert s₁ → V} {φ₂ : TadpoleVert s₂ → V}
    (hT₁ : G.MatchesTemplate (tadpoleTemplate s₁) φ₁)
    (hT₂ : G.MatchesTemplate (tadpoleTemplate s₂) φ₂)
    (hφ₁_H₁ : ∀ u, u ≠ tadpoleEnd s₁ → φ₁ u ∈ H₁)
    (hφ₂_H₂ : ∀ v, v ≠ tadpoleEnd s₂ → φ₂ v ∈ H₂)
    (hx₁S : φ₁ (tadpoleEnd s₁) ∈ S) (hx₂S : φ₂ (tadpoleEnd s₂) ∈ S)
    (hne_end : φ₁ (tadpoleEnd s₁) ≠ φ₂ (tadpoleEnd s₂))
    (hx₁X : φ₁ (tadpoleEnd s₁) ∈ X) (hx₂X : φ₂ (tadpoleEnd s₂) ∈ X)
    (hx₁_ex : ∃ v, v ≠ tadpoleEnd s₂ ∧ G.Adj (φ₁ (tadpoleEnd s₁)) (φ₂ v))
    (hx₂_no : ∀ u, u ≠ tadpoleEnd s₁ → ¬ G.Adj (φ₂ (tadpoleEnd s₂)) (φ₁ u)) : False := by
  obtain ⟨hdisj, hnocross⟩ :=
    tadpole_sep_disj_nocross hsep hφ₁_H₁ hφ₂_H₂ hx₁S hx₂S hne_end
  obtain ⟨_, hcommon⟩ := minimallySeparates_positiveBiclique_and_commonNeighbor hXY hsep
    hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.1
  obtain ⟨⟨u₁, hu₁H₁, hx₁u₁, hx₂u₁⟩, _⟩ :=
    hcommon _ hx₁S _ hx₂S hne_end (.inl ⟨hx₁X, hx₂X⟩)
  have hx₁_pos := complete_pos_of_adj_nonEnd hF hXY huniv hT₁ hT₂ hdisj hnocross
    (fun a ha h ↦ hx₂_no a ha h.symm) hx₁X
    (.inr ⟨u₁, hx₂u₁, hx₁u₁, fun v hv had ↦ hsep.not_adj_between hu₁H₁ (hφ₂_H₂ v hv) had⟩)
    hx₁_ex fun hY ↦ absurd hx₂X (Set.disjoint_right.mp hXY.disjoint hY)
  let v₂ : TadpoleVert s₂ := if h2 : 2 ≤ s₂.len then .inr ⟨1, h2⟩ else tadpoleY s₂
  have hv₂_ne : v₂ ≠ tadpoleEnd s₂ := by
    by_cases h2 : 2 ≤ s₂.len <;> simp [v₂, h2, tadpoleEnd_def]
  have hv₂_H₂ : φ₂ v₂ ∈ H₂ := hφ₂_H₂ v₂ hv₂_ne
  have hx₂v₂ : G.Adj (φ₂ (tadpoleEnd s₂)) (φ₂ v₂) := by
    by_cases h2 : 2 ≤ s₂.len
    · simp only [v₂, h2, ↓reduceDIte]; exact (hT₂.2.1 _ _).mp (tadpole_adj_tail s₂ (.inl rfl))
    · simp only [v₂, h2, ↓reduceDIte]; have hl1 : s₂.len = 1 := by have := s₂.len_pos; omega
      have heq : tadpoleEnd s₂ = tadpoleNeck s₂ := by
        rw [tadpoleEnd_def, tadpoleNeck_def]; exact congrArg Sum.inr (Fin.ext (by omega))
      exact heq ▸ (hT₂.2.1 _ _).mp (tadpole_adj_neck_y s₂)
  have hx₁v₂_pos := hx₁_pos v₂ (hXY.mem_of_mem_adj hx₂X hx₂v₂)
  obtain ⟨r, hr1, p, hpH₁, hp_inj, hp_disj₁, hp_step, hp_chord, hx₂p0, hx₂p_mid,
    ⟨w_end, hw_ne, hpr_w⟩, hp_no_cross₁⟩ := exists_shortest_component_walk hsep.connected_left
    (hsep.adj_of_mem hx₂S).1 hφ₁_H₁ (fun h ↦ hsep.notMem_S_of_mem_H1 h hx₁S)
    fun u huH₁ hxu a heq ↦ if ha : a = tadpoleEnd s₁ then
      hsep.notMem_S_of_mem_H1 huH₁ (heq ▸ ha ▸ hx₁S) else hx₂_no a ha (heq ▸ hxu)
  have hp_disj₂ : ∀ (i : Fin r) (b : TadpoleVert s₂), p i ≠ φ₂ b := fun i b heq ↦
    if hb : b = tadpoleEnd s₂ then hsep.notMem_S_of_mem_H1 (hpH₁ i) (heq ▸ hb ▸ hx₂S)
    else Set.disjoint_right.mp hsep.disjoint (hφ₂_H₂ b hb) (heq ▸ hpH₁ i)
  let Q₀ : Fin (r + 1) → V := Fin.cases (φ₂ (tadpoleEnd s₂)) p
  obtain ⟨hQ0inj, hQ0disj, hQ0step, hQ0chord, hQ0no⟩ := cons_bridge_props hr1 p φ₁ (tadpoleEnd s₁)
    hp_inj hp_disj₁ (fun i ↦ (hp_disj₂ i _).symm) (fun a ↦ (hdisj a _).symm) hp_step hp_chord
    hx₂p0 hx₂p_mid hp_no_cross₁ hx₂_no
  let P : Fin (r + 2) → V := Fin.cases (φ₂ v₂) Q₀
  obtain ⟨hPinj, hPdisj, hPstep, hPchord, hPno⟩ := cons_bridge_props (Nat.succ_pos r) Q₀ φ₁
    (tadpoleEnd s₁) hQ0inj hQ0disj
    (fun i : Fin (r + 1) ↦ by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      exacts [hT₂.1.ne hv₂_ne, (hp_disj₂ i' v₂).symm])
    (fun a ↦ (hdisj a v₂).symm) hQ0step hQ0chord hx₂v₂.symm
    (fun (i : Fin (r + 1)) hi ↦ by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      exacts [by dsimp at hi; omega,
        fun had ↦ hsep.not_adj_between (hpH₁ i') hv₂_H₂ had.symm])
    (fun (i : Fin (r + 1)) w hi hw ↦ by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      exacts [hx₂_no w hw, hQ0no i'.succ w (by simp at hi ⊢; omega) hw])
    fun a ha had ↦ hsep.not_adj_between (hφ₁_H₁ a ha) hv₂_H₂ had.symm
  exact bridge_prefix_contra hF hXY.symm (Set.union_comm X Y ▸ huniv) hsep.symm hT₂ hT₁
    hφ₂_H₂ hφ₁_H₁ hx₂S hx₁S (fun a b ↦ (hdisj b a).symm)
    (fun a b ha hb h ↦ hnocross b a hb ha h.symm) hx₁X hx₂_no hx₁_pos (by decide) hr1 p hpH₁
    hp_inj hp_disj₁ hp_step hp_chord hx₂p0 hx₂p_mid w_end hw_ne hpr_w hp_no_cross₁ P hPinj
    hPdisj hPstep hPchord (by simpa [P] using hXY.mem_of_mem_adj hx₂X hx₂v₂)
    (by simpa [P] using hx₁v₂_pos) (fun i b hi hb ↦ hPno i b (by omega) hb) fun i ↦ by
      rw [show (⟨2 + i.val, by omega⟩ : Fin (r + 2)) = i.succ.succ from Fin.ext (by dsimp; omega)]
      simp [P, Q₀]

private lemma same_none_u_ext {V : Type*} {G : SignedSimpleGraph V} (hF : IsCalFFree G)
    {X Y S H₁ H₂ : Set V} (hXY : G.IsSignedBigraphWith X Y) (huniv : X ∪ Y = Set.univ)
    (hsep : MinimallySeparates G S H₁ H₂) {s₁ s₂ : TadpoleShape}
    {φ₁ : TadpoleVert s₁ → V} {φ₂ : TadpoleVert s₂ → V}
    (hT₁ : G.MatchesTemplate (tadpoleTemplate s₁) φ₁)
    (hT₂ : G.MatchesTemplate (tadpoleTemplate s₂) φ₂)
    (hφ₁_H₁ : ∀ u, u ≠ tadpoleEnd s₁ → φ₁ u ∈ H₁)
    (hφ₂_H₂ : ∀ v, v ≠ tadpoleEnd s₂ → φ₂ v ∈ H₂)
    (hx₁S : φ₁ (tadpoleEnd s₁) ∈ S) (hx₂S : φ₂ (tadpoleEnd s₂) ∈ S)
    (hne_end : φ₁ (tadpoleEnd s₁) ≠ φ₂ (tadpoleEnd s₂))
    (hx₁X : φ₁ (tadpoleEnd s₁) ∈ X) (hx₂X : φ₂ (tadpoleEnd s₂) ∈ X)
    (hx₁_no : ∀ v, v ≠ tadpoleEnd s₂ → ¬ G.Adj (φ₁ (tadpoleEnd s₁)) (φ₂ v))
    (hx₂_no : ∀ u, u ≠ tadpoleEnd s₁ → ¬ G.Adj (φ₂ (tadpoleEnd s₂)) (φ₁ u))
    {u₁ u₂ : V} (hu₁H₁ : u₁ ∈ H₁) (hx₁u₁ : G.Adj (φ₁ (tadpoleEnd s₁)) u₁)
    (hx₂u₁ : G.Adj (φ₂ (tadpoleEnd s₂)) u₁) (hu₂H₂ : u₂ ∈ H₂)
    (hx₁u₂ : G.Adj (φ₁ (tadpoleEnd s₁)) u₂) (hx₂u₂ : G.Adj (φ₂ (tadpoleEnd s₂)) u₂) :
    ∀ a : TadpoleVert s₁, φ₁ a ∈ X → G.PosAdj u₁ (φ₁ a) := by
  have hu₁Y : u₁ ∈ Y := hXY.mem_of_mem_adj hx₁X hx₁u₁
  have hu₂Y : u₂ ∈ Y := hXY.mem_of_mem_adj hx₁X hx₁u₂
  obtain ⟨hdisj, hnocross⟩ :=
    tadpole_sep_disj_nocross hsep hφ₁_H₁ hφ₂_H₂ hx₁S hx₂S hne_end
  have hu₁_not₁ : ∀ a : TadpoleVert s₁, u₁ ≠ φ₁ a := fun a heq ↦
    if ha : a = tadpoleEnd s₁ then hsep.notMem_S_of_mem_H1 hu₁H₁ (heq ▸ ha ▸ hx₁S)
    else hx₂_no a ha (heq ▸ hx₂u₁)
  have hu₁_not₂ : ∀ b : TadpoleVert s₂, u₁ ≠ φ₂ b := fun b heq ↦
    if hb : b = tadpoleEnd s₂ then hsep.notMem_S_of_mem_H1 hu₁H₁ (heq ▸ hb ▸ hx₂S)
    else Set.disjoint_left.mp hsep.disjoint hu₁H₁ (heq ▸ hφ₂_H₂ b hb)
  have hprep₂ := prepend_one_matches hT₂ hu₁_not₂ hx₂u₁
    (fun b hb hadj ↦ hsep.not_adj_between hu₁H₁ (hφ₂_H₂ b hb) hadj)
  have hend₂' := prependTadpoleVert_end_of_pos s₂ one_pos (fun _ ↦ u₁) φ₂
  have hu₁_ex : ∃ a, a ≠ tadpoleEnd s₁ ∧ G.Adj u₁ (φ₁ a) := by
    by_contra hno; push Not at hno
    exact sum_of_prepend_one_contra hF.2.2.2.2.2.2.2.2.1 hT₂ (prepend_one_matches hT₁ hu₁_not₁
      hx₁u₁ hno) (prependTadpoleVert_end_of_pos s₁ one_pos _ _) hu₁_not₂
      (fun b _ ha heq ↦ let ⟨a', ha'⟩ := prepend_one_nonEnd_eq u₁ φ₁ ha
        hdisj a' b (ha'.symm.trans heq.symm))
      (fun b _ ha hadj ↦ by
        obtain ⟨a', ha'⟩ := prepend_one_nonEnd_eq u₁ φ₁ ha; rw [ha'] at hadj
        by_cases hbe : b = tadpoleEnd s₂ <;> by_cases hae : a' = tadpoleEnd s₁
        · exact not_adj_of_same_part hXY (.inl ⟨hx₂X, hx₁X⟩) (hbe ▸ hae ▸ hadj)
        · exact hx₂_no a' hae (hbe ▸ hadj)
        · exact hx₁_no b hbe (hae ▸ hadj.symm)
        · exact hnocross a' b hae hbe hadj.symm)
      hx₂u₁ (fun b hb hadj ↦ hsep.not_adj_between hu₁H₁ (hφ₂_H₂ b hb) hadj)
  have hhead₁ : ∃ h ∈ ({tadpoleW s₁, tadpoleY s₁, tadpoleZ s₁} : Set (TadpoleVert s₁)),
      G.Adj u₁ (φ₁ h) := by
    rw [← hend₂']
    refine head_adj_of_adj_nonEnd hF.2.2.2.2.2.2.2.2.1 hprep₂ hT₁
      (by rw [hend₂']; exact fun ⟨a, ha⟩ ↦ hu₁_not₁ a ha.symm) (fun v a hv ha ↦ ?_)
      (by rw [hend₂']; exact hu₁_ex)
    obtain ⟨b, hb⟩ := prepend_one_nonEnd_eq u₁ φ₂ hv; rw [hb]
    refine ⟨(hdisj a b).symm, fun h ↦ ?_⟩
    exact if hbe : b = tadpoleEnd s₂ then hx₂_no a ha (hbe ▸ h)
      else hnocross a b ha hbe h.symm
  intro a haX
  have hext := tadpole_extension_of_adj_head hF hXY huniv hT₁ (fun ⟨v, hv⟩ ↦ hu₁_not₁ v hv.symm)
    (.inl hx₁u₁) hhead₁ (.inr ⟨hu₁Y, haX⟩)
  by_cases hae : a = tadpoleEnd s₁
  · subst hae; refine posAdj_of_adj_not_neg hx₁u₁.symm fun hneg ↦ ?_
    have hp₁ := tadpole_mem_part hXY hT₁ hx₁X
    have h_ab : ∃ a' b' : TadpoleVert s₁, a' ≠ tadpoleEnd s₁ ∧ φ₁ a' ∈ X ∧ φ₁ b' ∈ Y ∧
        G.Adj u₁ (φ₁ a') ∧ G.Adj (φ₁ a') (φ₁ b') ∧ G.Adj (φ₁ b') (φ₁ (tadpoleEnd s₁)) := by
      by_cases hl1 : s₁.len = 1
      · have heq : tadpoleEnd s₁ = tadpoleNeck s₁ := by
          rw [tadpoleEnd_def, tadpoleNeck_def]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
        have hwX : φ₁ (tadpoleW s₁) ∈ X := (hp₁ _).1.mpr (by simp [tadpolePart_w, hl1])
        have hyY : φ₁ (tadpoleY s₁) ∈ Y := (hp₁ _).2.mpr (by simp [tadpolePart_y, hl1])
        have hu₁w := (tadpole_extension_of_adj_head hF hXY huniv hT₁
          (fun ⟨v, hv⟩ ↦ hu₁_not₁ v hv.symm) (.inl hx₁u₁) hhead₁ (.inr ⟨hu₁Y, hwX⟩)).1
        exact ⟨tadpoleW s₁, tadpoleY s₁, tadpoleW_ne_end s₁, hwX, hyY, hu₁w,
          (hT₁.2.1 _ _).mp (tadpole_adj_w_y s₁),
          heq ▸ ((hT₁.2.1 _ _).mp (tadpole_adj_neck_y s₁)).symm⟩
      · by_cases hl2 : s₁.len = 2
        · have hyX : φ₁ (tadpoleY s₁) ∈ X := (hp₁ _).1.mpr (by simp [tadpolePart_y, hl2])
          have hx2Y : φ₁ (.inr ⟨1, by omega⟩) ∈ Y :=
            (hp₁ _).2.mpr (by rw [tadpolePart_inr]; rfl)
          have hu₁y := (tadpole_extension_of_adj_head hF hXY huniv hT₁
            (fun ⟨v, hv⟩ ↦ hu₁_not₁ v hv.symm) (.inl hx₁u₁) hhead₁ (.inr ⟨hu₁Y, hyX⟩)).1
          have hneck_eq : (Sum.inr ⟨1, by omega⟩ : TadpoleVert s₁) = tadpoleNeck s₁ := by
            rw [tadpoleNeck_def]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
          exact ⟨tadpoleY s₁, .inr ⟨1, by omega⟩, tadpoleY_ne_end s₁, hyX, hx2Y, hu₁y,
            hneck_eq ▸ ((hT₁.2.1 _ _).mp (tadpole_adj_neck_y s₁)).symm,
            ((hT₁.2.1 _ _).mp (tadpole_adj_tail s₁ (.inl rfl))).symm⟩
        · have hl3 : 3 ≤ s₁.len := by have := s₁.len_pos; omega
          have hx3X : φ₁ (.inr ⟨2, by omega⟩) ∈ X :=
            (hp₁ _).1.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by simp))
          have hx2Y : φ₁ (.inr ⟨1, by omega⟩) ∈ Y :=
            (hp₁ _).2.mpr (by rw [tadpolePart_inr]; exact Fin.ext (by simp))
          have hu₁x3 := (tadpole_extension_of_adj_head hF hXY huniv hT₁
            (fun ⟨v, hv⟩ ↦ hu₁_not₁ v hv.symm) (.inl hx₁u₁) hhead₁ (.inr ⟨hu₁Y, hx3X⟩)).1
          exact ⟨.inr ⟨2, by omega⟩, .inr ⟨1, by omega⟩, by rw [tadpoleEnd_def]; simp, hx3X, hx2Y,
            hu₁x3, (hT₁.2.1 _ _).mp (tadpole_adj_tail s₁ (.inr rfl)),
            ((hT₁.2.1 _ _).mp (tadpole_adj_tail s₁ (.inl rfl))).symm⟩
    obtain ⟨a', b', ha'_ne, ha'X, hb'Y, hua', ha'b', hb'x⟩ := h_ab
    have hb'_ne : b' ≠ tadpoleEnd s₁ := fun hb ↦
      Set.disjoint_left.mp hXY.disjoint hx₁X (hb ▸ hb'Y)
    exact hF.2.2.2.2.2.2.2.1 (containsTemplate_D_of hXY hx₂X hx₁X ha'X hu₂Y hu₁Y hb'Y
      hne_end.symm (fun h ↦ hdisj a' (tadpoleEnd s₂) h.symm) (hT₁.1.ne ha'_ne).symm
      (fun h ↦ Set.disjoint_left.mp hsep.disjoint hu₁H₁ (h.symm ▸ hu₂H₂))
      (fun h ↦ Set.disjoint_left.mp hsep.disjoint (hφ₁_H₁ b' hb'_ne) (h ▸ hu₂H₂))
      (fun h ↦ hu₁_not₁ b' h) (fun had ↦ hx₂_no b' hb'_ne had)
      (fun had ↦ hsep.not_adj_between (hφ₁_H₁ a' ha'_ne) hu₂H₂ had)
      hneg.symm hx₂u₂ hx₂u₁ hx₁u₂ hb'x.symm hua'.symm ha'b')
  · by_cases haw : a = tadpoleW s₁
    · subst haw; refine posAdj_of_adj_not_neg hext.1 fun hneg ↦ ?_
      have hp₁ := tadpole_mem_part hXY hT₁ hx₁X
      have hneck_adj : G.Adj u₁ (φ₁ (tadpoleNeck s₁)) := by
        by_cases hl1 : s₁.len = 1
        · have heq_n : tadpoleNeck s₁ = tadpoleEnd s₁ := by
            rw [tadpoleNeck_def, tadpoleEnd_def]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
          exact heq_n ▸ hx₁u₁.symm
        · have hneckX : φ₁ (tadpoleNeck s₁) ∈ X := (hp₁ _).1.mpr
            (by simpa [tadpolePart_neck, tadpolePart_w] using (hp₁ (tadpoleW s₁)).1.mp haX)
          exact (tadpole_extension_of_adj_head hF hXY huniv hT₁
            (fun ⟨v, hv⟩ ↦ hu₁_not₁ v hv.symm) (.inl hx₁u₁) hhead₁ (.inr ⟨hu₁Y, hneckX⟩)).1
      obtain ⟨ψ', hTw3, hend3, hmem3⟩ := matchesTemplate_sW3_of_neg_w hXY.symm hT₁
        (fun ⟨v, hv⟩ ↦ hu₁_not₁ v hv.symm) hneck_adj hneg
      refine hF.2.2.2.2.2.2.2.2.1 sW3 (prependTadpoleShape s₂ 1) (containsTemplate_sum_of_disjoint
        hTw3 hprep₂ (hend3.trans hend₂'.symm) (fun u v hu hv heq ↦ ?_) (fun u v hu hv hadj ↦ ?_))
      · obtain ⟨b, hb⟩ := prepend_one_nonEnd_eq u₁ φ₂ hv; rw [hb] at heq
        rcases hmem3 u hu with h | h | h | h <;> exact hdisj _ b (h.symm.trans heq)
      · obtain ⟨b, hb⟩ := prepend_one_nonEnd_eq u₁ φ₂ hv; rw [hb] at hadj
        have hcross_w : ∀ {w : TadpoleVert s₁}, w ≠ tadpoleEnd s₁ → ¬ G.Adj (φ₁ w) (φ₂ b) :=
          fun hw ↦ if hbe : b = tadpoleEnd s₂ then fun had ↦ hx₂_no _ hw (hbe ▸ had.symm)
            else hnocross _ b hw hbe
        rcases hmem3 u hu with h | h | h | h <;> rw [h] at hadj
        · by_cases hne : tadpoleNeck s₁ = tadpoleEnd s₁
          · rw [hne] at hadj; exact if hbe : b = tadpoleEnd s₂ then
              not_adj_of_same_part hXY (.inl ⟨hx₁X, hx₂X⟩) (hbe ▸ hadj) else hx₁_no b hbe hadj
          · exact hcross_w hne hadj
        · exact hcross_w (tadpoleW_ne_end s₁) hadj
        · exact hcross_w (tadpoleY_ne_end s₁) hadj
        · exact hcross_w (tadpoleZ_ne_end s₁) hadj
    · exact hext.2 hae haw

private lemma case_same_none {V : Type*} {G : SignedSimpleGraph V} (hF : IsCalFFree G)
    {X Y S H₁ H₂ : Set V} (hXY : G.IsSignedBigraphWith X Y) (huniv : X ∪ Y = Set.univ)
    (hsep : MinimallySeparates G S H₁ H₂) {s₁ s₂ : TadpoleShape}
    {φ₁ : TadpoleVert s₁ → V} {φ₂ : TadpoleVert s₂ → V}
    (hT₁ : G.MatchesTemplate (tadpoleTemplate s₁) φ₁)
    (hT₂ : G.MatchesTemplate (tadpoleTemplate s₂) φ₂)
    (hφ₁_H₁ : ∀ u, u ≠ tadpoleEnd s₁ → φ₁ u ∈ H₁)
    (hφ₂_H₂ : ∀ v, v ≠ tadpoleEnd s₂ → φ₂ v ∈ H₂)
    (hx₁S : φ₁ (tadpoleEnd s₁) ∈ S) (hx₂S : φ₂ (tadpoleEnd s₂) ∈ S)
    (hne_end : φ₁ (tadpoleEnd s₁) ≠ φ₂ (tadpoleEnd s₂))
    (hx₁X : φ₁ (tadpoleEnd s₁) ∈ X) (hx₂X : φ₂ (tadpoleEnd s₂) ∈ X)
    (hx₁_no : ∀ v, v ≠ tadpoleEnd s₂ → ¬ G.Adj (φ₁ (tadpoleEnd s₁)) (φ₂ v))
    (hx₂_no : ∀ u, u ≠ tadpoleEnd s₁ → ¬ G.Adj (φ₂ (tadpoleEnd s₂)) (φ₁ u)) : False := by
  obtain ⟨hdisj, hnocross⟩ :=
    tadpole_sep_disj_nocross hsep hφ₁_H₁ hφ₂_H₂ hx₁S hx₂S hne_end
  obtain ⟨_, hcommon⟩ := minimallySeparates_positiveBiclique_and_commonNeighbor hXY hsep
    hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.1
  obtain ⟨⟨u₁, hu₁H₁, hx₁u₁, hx₂u₁⟩, ⟨u₂, hu₂H₂, hx₁u₂, hx₂u₂⟩⟩ :=
    hcommon _ hx₁S _ hx₂S hne_end (.inl ⟨hx₁X, hx₂X⟩)
  have hu₁Y : u₁ ∈ Y := hXY.mem_of_mem_adj hx₁X hx₁u₁
  have hu₂Y : u₂ ∈ Y := hXY.mem_of_mem_adj hx₁X hx₁u₂
  have hu₁_pos := same_none_u_ext hF hXY huniv hsep hT₁ hT₂ hφ₁_H₁ hφ₂_H₂ hx₁S hx₂S hne_end
    hx₁X hx₂X hx₁_no hx₂_no hu₁H₁ hx₁u₁ hx₂u₁ hu₂H₂ hx₁u₂ hx₂u₂
  have hu₂_pos := same_none_u_ext hF hXY huniv hsep.symm hT₂ hT₁ hφ₂_H₂ hφ₁_H₁ hx₂S hx₁S
    hne_end.symm hx₂X hx₁X hx₂_no hx₁_no hu₂H₂ hx₂u₂ hx₁u₂ hu₁H₁ hx₂u₁ hx₁u₁
  have hu₁_not₂ : ∀ b : TadpoleVert s₂, u₁ ≠ φ₂ b := fun b heq ↦
    if hb : b = tadpoleEnd s₂ then hsep.notMem_S_of_mem_H1 hu₁H₁ (heq ▸ hb ▸ hx₂S)
    else Set.disjoint_left.mp hsep.disjoint hu₁H₁ (heq ▸ hφ₂_H₂ b hb)
  have hu₂_not₁ : ∀ a : TadpoleVert s₁, u₂ ≠ φ₁ a := fun a heq ↦
    if ha : a = tadpoleEnd s₁ then hsep.notMem_S_of_mem_H2 hu₂H₂ (heq ▸ ha ▸ hx₁S)
    else Set.disjoint_left.mp hsep.disjoint (hφ₁_H₁ a ha) (heq ▸ hu₂H₂)
  have hu₁_not₁ : ∀ a : TadpoleVert s₁, u₁ ≠ φ₁ a := fun a heq ↦
    if ha : a = tadpoleEnd s₁ then hsep.notMem_S_of_mem_H1 hu₁H₁ (heq ▸ ha ▸ hx₁S)
    else hx₂_no a ha (heq ▸ hx₂u₁)
  have hu₂_not₂ : ∀ b : TadpoleVert s₂, u₂ ≠ φ₂ b := fun b heq ↦
    if hb : b = tadpoleEnd s₂ then hsep.notMem_S_of_mem_H2 hu₂H₂ (heq ▸ hb ▸ hx₂S)
    else hx₁_no b hb (heq ▸ hx₁u₂)
  have hprep₁ := prepend_one_matches hT₁ hu₂_not₁ hx₁u₂
    (fun a ha hadj ↦ hsep.not_adj_between (hφ₁_H₁ a ha) hu₂H₂ hadj.symm)
  have hprep₂ := prepend_one_matches hT₂ hu₁_not₂ hx₂u₁
    (fun b hb hadj ↦ hsep.not_adj_between hu₁H₁ (hφ₂_H₂ b hb) hadj)
  have hend₁' := prependTadpoleVert_end_of_pos s₁ one_pos (fun _ ↦ u₂) φ₁
  have hend₂' := prependTadpoleVert_end_of_pos s₂ one_pos (fun _ ↦ u₁) φ₂
  refine contra_of_complete_except_w hF hXY.symm false hprep₁ hprep₂
    (by rw [hend₁']; exact hu₂Y) (by rw [hend₂']; exact hu₁Y)
    (fun a b heq ↦ ?_) (fun a b ha hb hadj ↦ ?_) (fun b hbX ↦ ?_) (fun a haX ↦ ?_)
  · rcases (mem_range_prependTadpoleVert s₁ (fun _ ↦ u₂) φ₁ _).mp ⟨a, rfl⟩ with
      ⟨_, ha⟩ | ⟨a', ha'⟩ <;> rcases (mem_range_prependTadpoleVert s₂ (fun _ ↦ u₁) φ₂ _).mp
        ⟨b, rfl⟩ with ⟨_, hb⟩ | ⟨b', hb'⟩
    · dsimp at ha hb
      exact Set.disjoint_left.mp hsep.disjoint hu₁H₁ (by rw [hb, ← heq, ← ha]; exact hu₂H₂)
    · dsimp at ha; exact hu₂_not₂ b' (ha.trans (heq.trans hb'.symm))
    · dsimp at hb; exact hu₁_not₁ a' (hb.trans (heq.symm.trans ha'.symm))
    · exact hdisj a' b' (ha'.trans (heq.trans hb'.symm))
  · obtain ⟨a', ha'⟩ := prepend_one_nonEnd_eq u₂ φ₁ ha
    obtain ⟨b', hb'⟩ := prepend_one_nonEnd_eq u₁ φ₂ hb; rw [ha', hb'] at hadj
    by_cases hae : a' = tadpoleEnd s₁ <;> by_cases hbe : b' = tadpoleEnd s₂
    exacts [not_adj_of_same_part hXY (.inl ⟨hx₁X, hx₂X⟩) (hae ▸ hbe ▸ hadj),
      hx₁_no b' hbe (hae ▸ hadj), hx₂_no a' hae (hbe ▸ hadj.symm), hnocross a' b' hae hbe hadj]
  · rcases (mem_range_prependTadpoleVert s₂ (fun _ ↦ u₁) φ₂ _).mp ⟨b, rfl⟩ with
      ⟨_, hb⟩ | ⟨b', hb'⟩
    · dsimp at hb; exact absurd hbX (Set.disjoint_right.mp hXY.disjoint (hb ▸ hu₁Y))
    · have hp := hb' ▸ hu₂_pos b' (hb' ▸ hbX)
      exact ⟨by rw [hend₁']; exact hp.adj, fun _ ↦ by rw [hend₁']; exact hp⟩
  · rcases (mem_range_prependTadpoleVert s₁ (fun _ ↦ u₂) φ₁ _).mp ⟨a, rfl⟩ with
      ⟨_, ha⟩ | ⟨a', ha'⟩
    · dsimp at ha; exact absurd haX (Set.disjoint_right.mp hXY.disjoint (ha ▸ hu₂Y))
    · have hp := ha' ▸ hu₁_pos a' (ha' ▸ haX)
      exact ⟨by rw [hend₂']; exact hp.adj.symm, fun _ ↦ by rw [hend₂']; exact hp.symm⟩

/-- Assembling two induced tadpoles `(s₁, φ₁)` in `H₁ ∪ S` and `(s₂, φ₂)` in `H₂ ∪ S` meeting a
minimal separator `S` solely at their ends yields a contradiction under `IsCalFFree G`
(`arXiv:2512.14886`, lines 2517–2663). -/
theorem contradiction_of_tadpoles_across_separator {V : Type*} {G : SignedSimpleGraph V}
    (hF : IsCalFFree G) {X Y S H₁ H₂ : Set V} (hXY : G.IsSignedBigraphWith X Y)
    (huniv : X ∪ Y = Set.univ) (hsep : MinimallySeparates G S H₁ H₂) {s₁ s₂ : TadpoleShape}
    {φ₁ : TadpoleVert s₁ → V} {φ₂ : TadpoleVert s₂ → V}
    (hT₁ : G.MatchesTemplate (tadpoleTemplate s₁) φ₁)
    (hT₂ : G.MatchesTemplate (tadpoleTemplate s₂) φ₂)
    (hφ₁_H₁ : ∀ u, u ≠ tadpoleEnd s₁ → φ₁ u ∈ H₁)
    (hφ₂_H₂ : ∀ v, v ≠ tadpoleEnd s₂ → φ₂ v ∈ H₂)
    (hx₁S : φ₁ (tadpoleEnd s₁) ∈ S) (hx₂S : φ₂ (tadpoleEnd s₂) ∈ S) : False := by
  obtain ⟨hS_bic, _⟩ := minimallySeparates_positiveBiclique_and_commonNeighbor hXY hsep
    hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.1
  have hne_end : φ₁ (tadpoleEnd s₁) ≠ φ₂ (tadpoleEnd s₂) := fun h ↦
    hF.2.2.2.2.2.2.2.2.1 s₁ s₂ (containsTemplate_sum_of_disjoint hT₁ hT₂ h
      (fun a b ha hb h' ↦ Set.disjoint_left.mp hsep.disjoint (hφ₁_H₁ a ha) (h' ▸ hφ₂_H₂ b hb))
      (fun a b ha hb ↦ hsep.not_adj_between (hφ₁_H₁ a ha) (hφ₂_H₂ b hb)))
  obtain ⟨hdisj, hnocross⟩ :=
    tadpole_sep_disj_nocross hsep hφ₁_H₁ hφ₂_H₂ hx₁S hx₂S hne_end
  have opp_case : ∀ {X₀ Y₀ : Set V}, G.IsSignedBigraphWith X₀ Y₀ → X₀ ∪ Y₀ = Set.univ →
      G.PosAdj (φ₁ (tadpoleEnd s₁)) (φ₂ (tadpoleEnd s₂)) →
      φ₁ (tadpoleEnd s₁) ∈ X₀ → φ₂ (tadpoleEnd s₂) ∈ Y₀ → False := by
    intro X₀ Y₀ hXY₀ huniv₀ hxx_pos hx₁X hx₂Y
    by_cases hx₁_ex : ∃ v, v ≠ tadpoleEnd s₂ ∧ G.Adj (φ₁ (tadpoleEnd s₁)) (φ₂ v)
    · by_cases hx₂_ex : ∃ u, u ≠ tadpoleEnd s₁ ∧ G.Adj (φ₂ (tadpoleEnd s₂)) (φ₁ u)
      · have hhead₂ := head_adj_of_adj_nonEnd hF.2.2.2.2.2.2.2.2.1 hT₁ hT₂
          (fun ⟨v, hv⟩ ↦ hdisj (tadpoleEnd s₁) v hv.symm)
          (fun u v hu hv ↦ ⟨hdisj u v, hnocross u v hu hv⟩) hx₁_ex
        have hhead₁ := head_adj_of_adj_nonEnd hF.2.2.2.2.2.2.2.2.1 hT₂ hT₁
          (fun ⟨u, hu⟩ ↦ hdisj u (tadpoleEnd s₂) hu)
          (fun v u hv hu ↦ ⟨(hdisj u v).symm, fun h ↦ hnocross u v hu hv h.symm⟩) hx₂_ex
        refine contra_of_complete_except_w hF hXY₀ true hT₁ hT₂ hx₁X hx₂Y hdisj hnocross
          (fun b hbY ↦ ?_) (fun a haX ↦ ?_)
        · have hext := tadpole_extension_of_adj_head hF hXY₀ huniv₀ hT₂
            (fun ⟨v, hv⟩ ↦ hdisj (tadpoleEnd s₁) v hv.symm) (.inl hxx_pos.adj.symm) hhead₂
            (.inl ⟨hx₁X, hbY⟩)
          exact ⟨hext.1, fun hnw ↦ if hbe : b = tadpoleEnd s₂ then hbe ▸ hxx_pos
            else hext.2 hbe hnw⟩
        · have hext := tadpole_extension_of_adj_head hF hXY₀ huniv₀ hT₁
            (fun ⟨u, hu⟩ ↦ hdisj u (tadpoleEnd s₂) hu) (.inl hxx_pos.adj) hhead₁
            (.inr ⟨hx₂Y, haX⟩)
          exact ⟨hext.1.symm, fun hnw ↦ if hae : a = tadpoleEnd s₁ then hae ▸ hxx_pos
            else (hext.2 hae hnw).symm⟩
      · push Not at hx₂_ex
        exact case_opp_asym hF hXY₀.symm (Set.union_comm X₀ Y₀ ▸ huniv₀) hsep.symm hT₂ hT₁
          hφ₂_H₂ hφ₁_H₁ hx₂S hx₁S hx₂Y hx₁X hxx_pos.symm hx₂_ex hx₁_ex
    · push Not at hx₁_ex
      by_cases hx₂_ex : ∃ u, u ≠ tadpoleEnd s₁ ∧ G.Adj (φ₂ (tadpoleEnd s₂)) (φ₁ u)
      · exact case_opp_asym hF hXY₀ huniv₀ hsep hT₁ hT₂ hφ₁_H₁ hφ₂_H₂ hx₁S hx₂S hx₁X hx₂Y
          hxx_pos hx₁_ex hx₂_ex
      · push Not at hx₂_ex
        exact sum_of_prepend_one_contra hF.2.2.2.2.2.2.2.2.1 hT₂ hT₁ rfl
          (hdisj (tadpoleEnd s₁)) (fun b a _ ↦ (hdisj a b).symm)
          (fun b a ha hadj ↦ if hbe : b = tadpoleEnd s₂ then hx₂_ex a ha (hbe ▸ hadj)
            else hnocross a b ha hbe hadj.symm)
          hxx_pos.adj.symm hx₁_ex
  have same_case : ∀ {X₀ Y₀ : Set V}, G.IsSignedBigraphWith X₀ Y₀ → X₀ ∪ Y₀ = Set.univ →
      φ₁ (tadpoleEnd s₁) ∈ X₀ → φ₂ (tadpoleEnd s₂) ∈ X₀ → False := by
    intro X₀ Y₀ hXY₀ huniv₀ hx₁' hx₂'
    by_cases hx₁_ex : ∃ v, v ≠ tadpoleEnd s₂ ∧ G.Adj (φ₁ (tadpoleEnd s₁)) (φ₂ v)
    · by_cases hx₂_ex : ∃ u, u ≠ tadpoleEnd s₁ ∧ G.Adj (φ₂ (tadpoleEnd s₂)) (φ₁ u)
      · obtain ⟨_, hcommon₀⟩ := minimallySeparates_positiveBiclique_and_commonNeighbor hXY₀ hsep
          hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.1
        obtain ⟨⟨u₁, hu₁H₁, hx₁u₁, hx₂u₁⟩, ⟨u₂, hu₂H₂, hx₁u₂, hx₂u₂⟩⟩ :=
          hcommon₀ _ hx₁S _ hx₂S hne_end (.inl ⟨hx₁', hx₂'⟩)
        have hhead₂ := head_adj_of_adj_nonEnd hF.2.2.2.2.2.2.2.2.1 hT₁ hT₂
          (fun ⟨v, hv⟩ ↦ hdisj (tadpoleEnd s₁) v hv.symm)
          (fun u v hu hv ↦ ⟨hdisj u v, hnocross u v hu hv⟩) hx₁_ex
        have hhead₁ := head_adj_of_adj_nonEnd hF.2.2.2.2.2.2.2.2.1 hT₂ hT₁
          (fun ⟨u, hu⟩ ↦ hdisj u (tadpoleEnd s₂) hu)
          (fun v u hv hu ↦ ⟨(hdisj u v).symm, fun h ↦ hnocross u v hu hv h.symm⟩) hx₂_ex
        refine contra_of_complete_except_w hF hXY₀ false hT₁ hT₂ hx₁' hx₂' hdisj hnocross
          (fun b hbY ↦ ?_) (fun a haY ↦ ?_)
        · have hext := tadpole_extension_of_adj_head hF hXY₀ huniv₀ hT₂
            (fun ⟨v, hv⟩ ↦ hdisj (tadpoleEnd s₁) v hv.symm)
            (.inr ⟨u₁, hx₂u₁, hx₁u₁, fun v hv had ↦ hsep.not_adj_between hu₁H₁ (hφ₂_H₂ v hv) had⟩)
            hhead₂ (.inl ⟨hx₁', hbY⟩)
          exact ⟨hext.1, fun hnw ↦ hext.2 (fun he ↦
            Set.disjoint_left.mp hXY₀.disjoint hx₂' (he ▸ hbY)) hnw⟩
        · have hext := tadpole_extension_of_adj_head hF hXY₀ huniv₀ hT₁
            (fun ⟨u, hu⟩ ↦ hdisj u (tadpoleEnd s₂) hu)
            (.inr ⟨u₂, hx₁u₂, hx₂u₂, fun u hu had ↦
              hsep.not_adj_between (hφ₁_H₁ u hu) hu₂H₂ had.symm⟩)
            hhead₁ (.inl ⟨hx₂', haY⟩)
          exact ⟨hext.1.symm, fun hnw ↦ (hext.2 (fun he ↦
            Set.disjoint_left.mp hXY₀.disjoint hx₁' (he ▸ haY)) hnw).symm⟩
      · push Not at hx₂_ex
        exact case_same_one hF hXY₀ huniv₀ hsep hT₁ hT₂ hφ₁_H₁ hφ₂_H₂ hx₁S hx₂S hne_end hx₁' hx₂'
          hx₁_ex hx₂_ex
    · push Not at hx₁_ex
      by_cases hx₂_ex : ∃ u, u ≠ tadpoleEnd s₁ ∧ G.Adj (φ₂ (tadpoleEnd s₂)) (φ₁ u)
      · exact case_same_one hF hXY₀ huniv₀ hsep.symm hT₂ hT₁ hφ₂_H₂ hφ₁_H₁ hx₂S hx₁S
          hne_end.symm hx₂' hx₁' hx₂_ex hx₁_ex
      · push Not at hx₂_ex
        exact case_same_none hF hXY₀ huniv₀ hsep hT₁ hT₂ hφ₁_H₁ hφ₂_H₂ hx₁S hx₂S hne_end hx₁' hx₂'
          hx₁_ex hx₂_ex
  rcases Set.eq_univ_iff_forall.mp huniv (φ₁ (tadpoleEnd s₁)) with hx₁X | hx₁Y <;>
    rcases Set.eq_univ_iff_forall.mp huniv (φ₂ (tadpoleEnd s₂)) with hx₂X | hx₂Y
  exacts [same_case hXY huniv hx₁X hx₂X,
    opp_case hXY huniv (hS_bic ⟨hx₁S, hx₁X⟩ ⟨hx₂S, hx₂Y⟩) hx₁X hx₂Y,
    opp_case hXY.symm (Set.union_comm X Y ▸ huniv) (hS_bic ⟨hx₂S, hx₂X⟩ ⟨hx₁S, hx₁Y⟩).symm
      hx₁Y hx₂X,
    same_case hXY.symm (Set.union_comm X Y ▸ huniv) hx₁Y hx₂Y]

end SeparatorAssembly

end Papers.arxiv_2512_14886

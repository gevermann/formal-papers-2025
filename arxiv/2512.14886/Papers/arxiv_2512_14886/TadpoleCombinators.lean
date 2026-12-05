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
public import Papers.arxiv_2512_14886.ForbiddenProps
public import Papers.arxiv_2512_14886.Separators
public import Papers.arxiv_2512_14886.TadpoleBridge

import Papers.arxiv_2512_14886.ForbiddenBip
import Papers.arxiv_2512_14886.TadpoleExtend
import Mathlib.Tactic.FinCases

/-!
# Tadpole Combinators and Chordless-Bridge Helpers

Formalizes the Section 5 tadpole-pair assembly of Huang and Ye (`arXiv:2512.14886`, lines
2517–2663) — reusable template combinators and chordless-bridge lemmas:
- `containsTemplate_sum_of_disjoint`, `containsTemplate_join_of_disjoint`,
  `matchesTemplate_sW3_of_neg_w`, `head_adj_of_adj_nonEnd`, `contra_of_complete_except_w`,
  `complete_pos_of_adj_nonEnd`;
- `chordless_bridge_pos_chords_and_ext`: chord positivity and tadpole-extension along a chordless
  bridge path;
-/

public section

namespace Papers.arxiv_2512_14886

open SimpleGraph SimpleGraph.SignedSimpleGraph

section TemplateCombinators

private lemma fin2_cases (c : Fin 2) : c = 0 ∨ c = 1 := by fin_cases c <;> simp

/-- Vertices in the same partite set of a signed bigraph are non-adjacent. -/
theorem not_adj_of_same_part {V : Type*} {G : SignedSimpleGraph V} {A B : Set V}
    (hAB : G.IsSignedBigraphWith A B) {u v : V}
    (h : (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) : ¬ G.Adj u v := fun hadj ↦
  h.elim (fun ⟨ha, hb⟩ ↦ Set.disjoint_left.mp hAB.disjoint hb (hAB.mem_of_mem_adj ha hadj))
    fun ⟨ha, hb⟩ ↦ Set.disjoint_left.mp hAB.disjoint (hAB.mem_of_mem_adj' ha hadj.symm) hb

/-- An edge that is not negative is positive. -/
theorem posAdj_of_adj_not_neg {V : Type*} {G : SignedSimpleGraph V} {a b : V}
    (hadj : G.Adj a b) (hnot : ¬ G.NegAdj a b) : G.PosAdj a b :=
  (G.adj_iff_posAdj_or_negAdj.mp hadj).resolve_right hnot

/-- The neck of a tadpole of length at least `2` is distinct from its end. -/
theorem tadpoleNeck_ne_end_of_le {s : TadpoleShape} (hl : 2 ≤ s.len) :
    tadpoleNeck s ≠ tadpoleEnd s := by
  rw [tadpoleNeck_def, tadpoleEnd_def]; simp only [ne_eq, Sum.inr.injEq, Fin.ext_iff]; omega

/-- Two tadpoles lying on opposite sides of a minimal separator `S` with distinct ends in `S`
are vertex-disjoint and have no non-end cross-edges. -/
theorem tadpole_sep_disj_nocross {V : Type*} {G : SignedSimpleGraph V} {S H₁ H₂ : Set V}
    (hsep : MinimallySeparates G S H₁ H₂) {s₁ s₂ : TadpoleShape}
    {φ₁ : TadpoleVert s₁ → V} {φ₂ : TadpoleVert s₂ → V}
    (hφ₁ : ∀ u, u ≠ tadpoleEnd s₁ → φ₁ u ∈ H₁) (hφ₂ : ∀ v, v ≠ tadpoleEnd s₂ → φ₂ v ∈ H₂)
    (hx₁S : φ₁ (tadpoleEnd s₁) ∈ S) (hx₂S : φ₂ (tadpoleEnd s₂) ∈ S)
    (hne : φ₁ (tadpoleEnd s₁) ≠ φ₂ (tadpoleEnd s₂)) : (∀ u v, φ₁ u ≠ φ₂ v) ∧
      (∀ u v, u ≠ tadpoleEnd s₁ → v ≠ tadpoleEnd s₂ → ¬ G.Adj (φ₁ u) (φ₂ v)) := by
  refine ⟨fun u v heq ↦ ?_, fun u v hu hv ↦ hsep.not_adj_between (hφ₁ u hu) (hφ₂ v hv)⟩
  by_cases hu : u = tadpoleEnd s₁ <;> by_cases hv : v = tadpoleEnd s₂
  · subst hu hv; exact hne heq
  · subst hu; exact hsep.notMem_S_of_mem_H2 (hφ₂ v hv) (heq ▸ hx₁S)
  · subst hv; exact hsep.notMem_S_of_mem_H1 (hφ₁ u hu) (heq.symm ▸ hx₂S)
  · exact Set.disjoint_left.mp hsep.disjoint (hφ₁ u hu) (heq ▸ hφ₂ v hv)

/-- Vertices along a path in a signed bigraph alternate between the two partite sets. -/
theorem path_mem_part {V : Type*} {G : SignedSimpleGraph V} {A B : Set V}
    (hAB : G.IsSignedBigraphWith A B) {n : ℕ} (P : Fin n → V) (hn : 0 < n) (h0 : P ⟨0, hn⟩ ∈ A)
    (hstep : ∀ (i : Fin n) (hi : i.val + 1 < n), G.Adj (P i) (P ⟨i.val + 1, hi⟩)) :
    ∀ (m : ℕ) (hm : m < n), (m % 2 = 0 → P ⟨m, hm⟩ ∈ A) ∧ (m % 2 = 1 → P ⟨m, hm⟩ ∈ B) := by
  intro m; induction m with
  | zero => exact fun _ ↦ ⟨fun _ ↦ h0, fun h ↦ by cases h⟩
  | succ m ih =>
    intro hm; have hm0 : m < n := Nat.lt_of_succ_lt hm; have hst := hstep ⟨m, hm0⟩ hm
    exact ⟨fun _ ↦ hAB.mem_of_mem_adj' ((ih hm0).2 (by omega)) hst.symm,
      fun _ ↦ hAB.mem_of_mem_adj ((ih hm0).1 (by omega)) hst⟩

/-- Bipartite partite-set membership of every vertex of an induced tadpole with end in `A`. -/
theorem tadpole_mem_part {V : Type*} {G : SignedSimpleGraph V} {A B : Set V}
    (hAB : G.IsSignedBigraphWith A B) {s : TadpoleShape} {ψ : TadpoleVert s → V}
    (hT : G.MatchesTemplate (tadpoleTemplate s) ψ) (hend : ψ (tadpoleEnd s) ∈ A) :
    ∀ v : TadpoleVert s, (ψ v ∈ A ↔ tadpolePart s v = 0) ∧ (ψ v ∈ B ↔ tadpolePart s v = 1) := by
  have hadj : ∀ {u v}, (tadpoleTemplate s).toSimpleGraph.Adj u v → G.Adj (ψ u) (ψ v) :=
    fun h ↦ (hT.2.1 _ _).mp h
  have htail := path_mem_part hAB (fun i : Fin s.len ↦ ψ (.inr i)) s.len_pos
    (by simpa [tadpoleEnd_def] using hend) fun i _ ↦ hadj (tadpole_adj_tail s (.inl rfl))
  have hneck := htail (s.len - 1) (Nat.sub_lt s.len_pos one_pos)
  have hny := hadj (tadpole_adj_neck_y s); have hnz := hadj (tadpole_adj_neck_z s)
  have hwy := hadj (tadpole_adj_w_y s)
  have hmem : ∀ v, (tadpolePart s v = 0 → ψ v ∈ A) ∧ (tadpolePart s v = 1 → ψ v ∈ B) := by
    rintro (a | ⟨i, hi⟩)
    · rcases Nat.mod_two_eq_zero_or_one (s.len - 1) with hp | hp <;> fin_cases a
      exacts [⟨fun _ ↦ hAB.mem_of_mem_adj' (hAB.mem_of_mem_adj (hneck.1 hp) hny) hwy,
          by simp [hp]⟩, ⟨by simp [hp], fun _ ↦ hAB.mem_of_mem_adj (hneck.1 hp) hny⟩,
        ⟨by simp [hp], fun _ ↦ hAB.mem_of_mem_adj (hneck.1 hp) hnz⟩,
        ⟨by simp [hp], fun _ ↦
          hAB.mem_of_mem_adj (hAB.mem_of_mem_adj' (hneck.2 hp) hny.symm) hwy.symm⟩,
        ⟨fun _ ↦ hAB.mem_of_mem_adj' (hneck.2 hp) hny.symm, by simp [hp]⟩,
        ⟨fun _ ↦ hAB.mem_of_mem_adj' (hneck.2 hp) hnz.symm, by simp [hp]⟩]
    · exact ⟨fun h ↦ (htail i hi).1 (congrArg Fin.val h),
        fun h ↦ (htail i hi).2 (congrArg Fin.val h)⟩
  intro v; rcases fin2_cases (tadpolePart s v) with hp | hp
  · exact ⟨⟨fun _ ↦ hp, fun _ ↦ (hmem v).1 hp⟩,
      ⟨fun hvB ↦ absurd ((hmem v).1 hp) (Set.disjoint_right.mp hAB.disjoint hvB), by simp [hp]⟩⟩
  · exact ⟨⟨fun hvA ↦ absurd ((hmem v).2 hp) (Set.disjoint_left.mp hAB.disjoint hvA),
      by simp [hp]⟩, ⟨fun _ ↦ hp, fun _ ↦ (hmem v).2 hp⟩⟩

/-- Two induced tadpoles sharing only their end vertex and having no edges between non-end
vertices form an induced `sumTemplate` in `G`. -/
theorem containsTemplate_sum_of_disjoint {V : Type*} {G : SignedSimpleGraph V}
    {s₁ s₂ : TadpoleShape} {ψ₁ : TadpoleVert s₁ → V} {ψ₂ : TadpoleVert s₂ → V}
    (hT₁ : G.MatchesTemplate (tadpoleTemplate s₁) ψ₁)
    (hT₂ : G.MatchesTemplate (tadpoleTemplate s₂) ψ₂)
    (hend : ψ₁ (tadpoleEnd s₁) = ψ₂ (tadpoleEnd s₂))
    (hdisj : ∀ u v, u ≠ tadpoleEnd s₁ → v ≠ tadpoleEnd s₂ → ψ₁ u ≠ ψ₂ v)
    (hnocross : ∀ u v, u ≠ tadpoleEnd s₁ → v ≠ tadpoleEnd s₂ → ¬ G.Adj (ψ₁ u) (ψ₂ v)) :
    G.ContainsTemplate (sumTemplate s₁ s₂) := by
  let φ : SumVert s₁ s₂ → V
    | .inl u => ψ₁ u | .inr (.inl a) => ψ₂ (.inl a)
    | .inr (.inr j) => ψ₂ (.inr ⟨j.val + 1, by have := j.isLt; omega⟩)
  have hφ_inr : ∀ v, φ (sumInr s₁ s₂ v) = ψ₂ v := by
    rintro (a | ⟨j, hj⟩); · rfl
    · by_cases hj0 : j = 0
      · subst hj0; exact (congrArg φ (sumInr_end s₁ s₂)).trans hend
      · rw [sumInr_inr_def]; simp only [hj0, ↓reduceDIte, φ]
        exact congrArg (ψ₂ ∘ Sum.inr) (Fin.ext (by dsimp; omega))
  have hdec : ∀ z : SumVert s₁ s₂,
      (∃ u, z = .inl u ∧ u ≠ tadpoleEnd s₁) ∨ (∃ v, z = sumInr s₁ s₂ v) := by
    rintro (u | (a | ⟨j, hj⟩))
    · exact if hu : u = tadpoleEnd s₁ then .inr ⟨tadpoleEnd s₂, (hu ▸ sumInr_end s₁ s₂).symm⟩
        else .inl ⟨u, rfl, hu⟩
    exacts [.inr ⟨.inl a, rfl⟩, .inr ⟨.inr ⟨j + 1, by omega⟩, by simp [sumInr_inr_def]⟩]
  have hm : G.MatchesTemplate (sumTemplate s₁ s₂) φ := by
    refine ⟨fun x y hxy ↦ ?_, fun x y ↦ ⟨fun h ↦ h.elim
        (fun ⟨a, b, ha, hb, hab⟩ ↦ ha ▸ hb ▸ (hT₁.2.1 a b).mp hab)
        (fun ⟨c, d, hc, hd, hcd⟩ ↦ hc ▸ hd ▸
          by rw [hφ_inr, hφ_inr]; exact (hT₂.2.1 c d).mp hcd), fun hadj ↦ ?_⟩,
      fun _ _ hp ↦ False.elim hp, fun x y hn ↦ ?_⟩
    · rcases hdec x with ⟨u, rfl, hu⟩ | ⟨v, rfl⟩ <;> rcases hdec y with ⟨u', rfl, hu'⟩ | ⟨v', rfl⟩
      · exact congrArg Sum.inl (hT₁.1 hxy)
      · rw [hφ_inr] at hxy; exact if hv' : v' = tadpoleEnd s₂ then
          absurd (hT₁.1 (hxy.trans (hv' ▸ hend.symm))) hu else absurd hxy (hdisj u v' hu hv')
      · rw [hφ_inr] at hxy; exact if hv : v = tadpoleEnd s₂ then
          absurd (hT₁.1 (hxy.symm.trans (hv ▸ hend.symm))) hu'
          else absurd hxy.symm (hdisj u' v hu' hv)
      · rw [hφ_inr, hφ_inr] at hxy; exact congrArg (sumInr s₁ s₂) (hT₂.1 hxy)
    · rcases hdec x with ⟨u, rfl, hu⟩ | ⟨v, rfl⟩ <;> rcases hdec y with ⟨u', rfl, hu'⟩ | ⟨v', rfl⟩
      · exact .inl ⟨u, u', rfl, rfl, (hT₁.2.1 u u').mpr hadj⟩
      · rw [hφ_inr] at hadj; exact if hv' : v' = tadpoleEnd s₂ then hv' ▸ sumInr_end s₁ s₂ ▸
          .inl ⟨u, tadpoleEnd s₁, rfl, rfl, (hT₁.2.1 _ _).mpr (hend ▸ hv' ▸ hadj)⟩
          else absurd hadj (hnocross u v' hu hv')
      · rw [hφ_inr] at hadj; exact if hv : v = tadpoleEnd s₂ then hv ▸ sumInr_end s₁ s₂ ▸
          .inl ⟨tadpoleEnd s₁, u', rfl, rfl, (hT₁.2.1 _ _).mpr (hend ▸ hv ▸ hadj)⟩
          else absurd hadj.symm (hnocross u' v hu' hv)
      · rw [hφ_inr, hφ_inr] at hadj; exact .inr ⟨v, v', rfl, rfl, (hT₂.2.1 v v').mpr hadj⟩
    · rcases hn with ⟨a, b, rfl, rfl, hab⟩ | ⟨c, d, rfl, rfl, hcd⟩
      exacts [hT₁.2.2.2 a b hab, by rw [hφ_inr, hφ_inr]; exact hT₂.2.2.2 c d hcd]
  exact ⟨hm.pullback, hm.pullback_realizes, ⟨hm.pullbackEmbedding⟩⟩

/-- Two vertex-disjoint induced tadpoles with no edges between non-end vertices and complete
opposite-part cross-adjacencies from each end vertex (positive up to `joinCrossPos`) form an
induced `joinTemplate` in `G`. -/
theorem containsTemplate_join_of_disjoint {V : Type*} {G : SignedSimpleGraph V} {A B : Set V}
    (hAB : G.IsSignedBigraphWith A B) {s₁ s₂ : TadpoleShape} (xxAdj : Bool)
    {ψ₁ : TadpoleVert s₁ → V} {ψ₂ : TadpoleVert s₂ → V}
    (hT₁ : G.MatchesTemplate (tadpoleTemplate s₁) ψ₁)
    (hT₂ : G.MatchesTemplate (tadpoleTemplate s₂) ψ₂) (hend₁ : ψ₁ (tadpoleEnd s₁) ∈ A)
    (hend₂ : if xxAdj then ψ₂ (tadpoleEnd s₂) ∈ B else ψ₂ (tadpoleEnd s₂) ∈ A)
    (hdisj : ∀ a b, ψ₁ a ≠ ψ₂ b)
    (hnocross : ∀ a b, a ≠ tadpoleEnd s₁ → b ≠ tadpoleEnd s₂ → ¬ G.Adj (ψ₁ a) (ψ₂ b))
    (hadj₁ : ∀ b : TadpoleVert s₂, ψ₂ b ∈ B → G.Adj (ψ₁ (tadpoleEnd s₁)) (ψ₂ b) ∧
      (¬ (s₂.isW1 = true ∧ xxAdj = true ∧ b = tadpoleW s₂) →
        G.PosAdj (ψ₁ (tadpoleEnd s₁)) (ψ₂ b)))
    (hadj₂ : ∀ a : TadpoleVert s₁, (if xxAdj then ψ₁ a ∈ A else ψ₁ a ∈ B) →
      G.Adj (ψ₁ a) (ψ₂ (tadpoleEnd s₂)) ∧
      (¬ (s₁.isW1 = true ∧ xxAdj = true ∧ a = tadpoleW s₁) →
        G.PosAdj (ψ₁ a) (ψ₂ (tadpoleEnd s₂)))) :
    G.ContainsTemplate (joinTemplate s₁ s₂ xxAdj) := by
  have hp₁ := tadpole_mem_part hAB hT₁ hend₁
  have hp_inr : ∀ b : TadpoleVert s₂, (ψ₂ b ∈ A ↔ joinPart s₁ s₂ xxAdj (.inr b) = 0) ∧
      (ψ₂ b ∈ B ↔ joinPart s₁ s₂ xxAdj (.inr b) = 1) := fun b ↦ by
    cases xxAdj
    · simpa [joinPart_inr] using tadpole_mem_part hAB hT₂ (by simpa using hend₂) b
    · have hp₂ := tadpole_mem_part hAB.symm hT₂ (by simpa using hend₂) b
      simp only [joinPart_inr, ↓reduceIte]
      rcases fin2_cases (tadpolePart s₂ b) with h | h <;> simp [hp₂.1, hp₂.2, h]
  have hmem_a : ∀ a, joinPart s₁ s₂ xxAdj (.inl a) ≠
      joinPart s₁ s₂ xxAdj (.inr (tadpoleEnd s₂)) → (if xxAdj then ψ₁ a ∈ A else ψ₁ a ∈ B) :=
    fun a hne ↦ by
      cases xxAdj <;> simp only [joinPart_inl, joinPart_inr, Bool.false_eq_true, ↓reduceIte,
          tadpolePart_end] at hne ⊢
      exacts [(hp₁ a).2.mpr ((fin2_cases _).resolve_left hne),
        (hp₁ a).1.mpr ((fin2_cases _).resolve_right (by simpa using hne))]
  have hcross_iff : ∀ a b, joinCrossEdge s₁ s₂ xxAdj a b ↔ G.Adj (ψ₁ a) (ψ₂ b) := fun a b ↦ by
    refine ⟨fun h ↦ h.elim (fun ⟨ha, hb1⟩ ↦ ha ▸ (hadj₁ b ((hp_inr b).2.mpr hb1)).1)
        (fun ⟨hb, hne⟩ ↦ hb ▸ (hadj₂ a (hmem_a a (hb ▸ hne))).1), fun hadj ↦ ?_⟩
    by_cases ha : a = tadpoleEnd s₁
    · exact ha ▸ .inl ⟨rfl, (hp_inr b).2.mp (hAB.mem_of_mem_adj hend₁ (ha ▸ hadj))⟩
    · by_cases hb : b = tadpoleEnd s₂
      · subst hb; refine .inr ⟨rfl, ?_⟩; cases xxAdj
        · simp [joinPart_inl, joinPart_inr,
            (hp₁ a).2.mp (hAB.mem_of_mem_adj (by simpa using hend₂) hadj.symm)]
        · simp [joinPart_inl, joinPart_inr,
            (hp₁ a).1.mp (hAB.mem_of_mem_adj' (by simpa using hend₂) hadj)]
      · exact absurd hadj (hnocross a b ha hb)
  have hm : G.MatchesTemplate (joinTemplate s₁ s₂ xxAdj) (Sum.elim ψ₁ ψ₂) := by
    refine ⟨?_, fun u v ↦ ?_, fun u v hp ↦ ?_, fun u v hn ↦ ?_⟩
    · rintro (a | b) (a' | b') heq; exacts [congrArg Sum.inl (hT₁.1 heq),
        absurd heq (hdisj a b'), absurd heq.symm (hdisj a' b), congrArg Sum.inr (hT₂.1 heq)]
    · rcases u with a | b <;> rcases v with a' | b'
      exacts [hT₁.2.1 a a', hcross_iff a b',
        by rw [joinTemplate_adj _ _ _ (.inr b) (.inl a'), joinAdjPred_inr_inl, G.adj_comm]
           exact hcross_iff a' b, hT₂.2.1 b b']
    · have hpos : ∀ a b, joinCrossPos s₁ s₂ xxAdj a b → G.PosAdj (ψ₁ a) (ψ₂ b) := by
        rintro a b ⟨⟨rfl, hb1⟩ | ⟨rfl, hne⟩, hn1, hn2⟩
        exacts [(hadj₁ b ((hp_inr b).2.mpr hb1)).2 fun h ↦ hn1 ⟨rfl, h⟩,
          (hadj₂ a (hmem_a a hne)).2 fun h ↦ hn2 ⟨rfl, h⟩]
      rcases u with a | b <;> rcases v with a' | b'
      exacts [False.elim hp, hpos a b' hp, (hpos a' b hp).symm, False.elim hp]
    · rcases u with a | b <;> rcases v with a' | b'
      exacts [hT₁.2.2.2 a a' hn, False.elim hn, False.elim hn, hT₂.2.2.2 b b' hn]
  exact ⟨hm.pullback, hm.pullback_realizes, ⟨hm.pullbackEmbedding⟩⟩

/-- If `u ∉ Set.range ψ` is adjacent to `ψ (tadpoleNeck s)` and negatively adjacent to
`ψ (tadpoleW s)` in a signed bigraph `G`, then `{u, neck, w, y, z}` induces `tadpoleTemplate sW3`
with end `u`. -/
theorem matchesTemplate_sW3_of_neg_w {V : Type*} {G : SignedSimpleGraph V} {A B : Set V}
    (hAB : G.IsSignedBigraphWith A B) {s : TadpoleShape} {ψ : TadpoleVert s → V}
    (hT : G.MatchesTemplate (tadpoleTemplate s) ψ) {u : V} (hu_not : u ∉ Set.range ψ)
    (hu_neck : G.Adj u (ψ (tadpoleNeck s))) (hu_w : G.NegAdj u (ψ (tadpoleW s))) :
    ∃ ψ' : TadpoleVert sW3 → V, G.MatchesTemplate (tadpoleTemplate sW3) ψ' ∧
      ψ' (tadpoleEnd sW3) = u ∧ ∀ v, v ≠ tadpoleEnd sW3 →
        ψ' v ∈ ({ψ (tadpoleNeck s), ψ (tadpoleW s), ψ (tadpoleY s),
          ψ (tadpoleZ s)} : Set V) := by
  let ψ' : TadpoleVert sW3 → V
    | .inl a => ψ (.inl a) | .inr ⟨i, _⟩ => if i = 0 then u else ψ (tadpoleNeck s)
  have hwy := (hT.2.1 _ _).mp (tadpole_adj_w_y s); have hwz := (hT.2.1 _ _).mp (tadpole_adj_w_z s)
  have hny := hT.2.2.2 _ _ (tadpole_neg_neck_y s); have hnz := hT.2.2.2 _ _ (tadpole_neg_neck_z s)
  have hsame : ∀ a ∈ ({tadpoleY s, tadpoleZ s} : Set (TadpoleVert s)), ¬ G.Adj u (ψ a) := by
    intro a ha hadj; have hwa := ha.elim (fun h ↦ h ▸ hwy) (fun h ↦ h ▸ hwz)
    rcases hAB.mem_of_adj hu_w.adj with ⟨huA, hwB⟩ | ⟨huB, hwA⟩
    exacts [not_adj_of_same_part hAB (.inl ⟨huA, hAB.mem_of_mem_adj' hwB hwa.symm⟩) hadj,
      not_adj_of_same_part hAB (.inr ⟨huB, hAB.mem_of_mem_adj hwA hwa⟩) hadj]
  have hn_wn : ¬ G.Adj (ψ (tadpoleW s)) (ψ (tadpoleNeck s)) := fun h ↦
    tadpolePart_valid s ((hT.2.1 _ _).mpr h) (by simp)
  have inr2 : ∀ j : Fin sW3.len, j = ⟨0, sW3.len_pos⟩ ∨ j = ⟨1, by decide⟩ := fun ⟨j, hj⟩ ↦ by
    change j < 2 at hj; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp
  have hs3t : sW3.isType2 = true := rfl; have hs3l : sW3.len = 2 := rfl
  have hadj_io : ∀ a j, (tadpoleTemplate sW3).toSimpleGraph.Adj (.inl a) (.inr j) ↔
      G.Adj (ψ' (.inl a)) (ψ' (.inr j)) := fun a j ↦ by
    rw [tadpoleTemplate_adj, tadpoleAdjPred_inl_inr, tadpoleNegPred_inl_inr]
    rcases inr2 j with rfl | rfl <;> fin_cases a <;> dsimp only [ψ'] <;>
      simp only [↓reduceIte, Nat.one_ne_zero]
    exacts [iff_of_true (by simp only [hs3t, hs3l]; decide) hu_w.adj.symm,
      iff_of_false (by simp only [hs3t, hs3l]; decide) fun h ↦ hsame _ (.inl rfl) h.symm,
      iff_of_false (by simp only [hs3t, hs3l]; decide) fun h ↦ hsame _ (.inr rfl) h.symm,
      iff_of_false (by simp only [hs3t, hs3l]; decide) hn_wn,
      iff_of_true (by simp only [hs3t, hs3l]; decide) hny.adj.symm,
      iff_of_true (by simp only [hs3t, hs3l]; decide) hnz.adj.symm]
  have hneg_io : ∀ a j, (tadpoleTemplate sW3).reqNeg.Adj (.inl a) (.inr j) →
      G.NegAdj (ψ' (.inl a)) (ψ' (.inr j)) := fun a j hn ↦ by
    rw [tadpoleTemplate_reqNeg, tadpoleNegPred_inl_inr] at hn
    rcases inr2 j with rfl | rfl <;> fin_cases a <;> dsimp only [ψ']
    exacts [hu_w.symm, absurd hn (by simp only [hs3t, hs3l]; decide),
      absurd hn (by simp only [hs3t, hs3l]; decide),
      absurd hn (by simp only [hs3t, hs3l]; decide), hny.symm, hnz.symm]
  refine ⟨ψ', ⟨?_, fun x y ↦ ?_, fun _ _ hp ↦ False.elim hp, fun x y hn ↦ ?_⟩, rfl, ?_⟩
  · rintro (a | i) (b | j) heq
    · exact congrArg Sum.inl (Sum.inl.inj (hT.1 heq))
    · rcases inr2 j with rfl | rfl; exacts [absurd heq.symm fun h ↦ hu_not ⟨.inl a, h.symm⟩,
        absurd (hT.1 heq) (by simp [tadpoleNeck_def])]
    · rcases inr2 i with rfl | rfl; exacts [absurd heq fun h ↦ hu_not ⟨.inl b, h.symm⟩,
        absurd (hT.1 heq) (by simp [tadpoleNeck_def])]
    · rcases inr2 i with rfl | rfl <;> rcases inr2 j with rfl | rfl
      exacts [rfl, absurd heq fun h ↦ hu_not ⟨tadpoleNeck s, h.symm⟩,
        absurd heq.symm fun h ↦ hu_not ⟨tadpoleNeck s, h.symm⟩, rfl]
  · rcases x with a | i <;> rcases y with b | j
    · exact (by simp [tadpoleAdjPred_inl_inl] :
          (tadpoleTemplate sW3).toSimpleGraph.Adj (.inl a) (.inl b) ↔
            (tadpoleTemplate s).toSimpleGraph.Adj (.inl a) (.inl b)).trans (hT.2.1 _ _)
    · exact hadj_io a j
    · exact ⟨fun h ↦ ((hadj_io b i).mp h.symm).symm, fun h ↦ ((hadj_io b i).mpr h.symm).symm⟩
    · rw [tadpoleTemplate_adj, tadpoleAdjPred_inr_inr]
      rcases inr2 i with rfl | rfl <;> rcases inr2 j with rfl | rfl <;>
        dsimp only [ψ'] <;> simp [hu_neck, hu_neck.symm]
  · rcases x with a | i <;> rcases y with b | j
    exacts [False.elim (tadpoleNegPred_inl_inl _ a b hn), hneg_io a j hn,
      (hneg_io b i hn.symm).symm, False.elim (tadpoleNegPred_inr_inr _ i j hn)]
  · rintro (a | i) hne
    · fin_cases a; exacts [.inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl))]
    · rcases inr2 i with rfl | rfl; exacts [absurd (by simp [tadpoleEnd_def]) hne, .inl rfl]

/-- Every non-end vertex of a one-step prepended tadpole evaluates to an original vertex. -/
theorem prepend_one_nonEnd_eq {V : Type*} {s : TadpoleShape} (u : V) (φ : TadpoleVert s → V)
    {v : TadpoleVert (prependTadpoleShape s 1)}
    (hv : v ≠ tadpoleEnd (prependTadpoleShape s 1)) :
    ∃ w : TadpoleVert s, prependTadpoleVert s (fun _ ↦ u) φ v = φ w := by
  rcases v with c | ⟨i, hi⟩
  · exact ⟨.inl c, prependTadpoleVert_inl s (fun _ ↦ u) φ c⟩
  · have hi0 : 1 ≤ i := Nat.pos_of_ne_zero fun h0 ↦
      hv (by rw [tadpoleEnd_def]; exact congrArg Sum.inr (Fin.ext h0))
    have hlt : i - 1 < s.len := by have := prependTadpoleShape_len s 1; omega
    exact ⟨.inr ⟨i - 1, hlt⟩, prependTadpoleVert_inr_ge s _ _ _ hi0 hlt⟩

/-- Prepending a single vertex adjacent solely to the end of an induced tadpole yields a
longer induced tadpole. -/
theorem prepend_one_matches {V : Type*} {G : SignedSimpleGraph V} {s : TadpoleShape}
    {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    {u : V} (hu_not : ∀ w : TadpoleVert s, u ≠ φ w) (hadj_end : G.Adj (φ (tadpoleEnd s)) u)
    (hno : ∀ w : TadpoleVert s, w ≠ tadpoleEnd s → ¬ G.Adj u (φ w)) :
    G.MatchesTemplate (tadpoleTemplate (prependTadpoleShape s 1))
      (prependTadpoleVert s (fun _ ↦ u) φ) :=
  prepend_path_to_tadpole hT one_pos (fun _ ↦ u) (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun _ ↦ hu_not) (fun i _ ↦ by exfalso; have := i.isLt; omega)
    (fun _ j _ ↦ by exfalso; have := j.isLt; omega) hadj_end.symm
    fun _ w hnot ↦ hno w fun hw ↦ hnot ⟨by omega, hw⟩

/-- If the end of `ψ₁` is adjacent to some non-end vertex of `ψ₂` and `G` avoids `sumTemplate`,
then `ψ₁ (tadpoleEnd s₁)` must be adjacent to a head `w, y, z` of `ψ₂`. -/
theorem head_adj_of_adj_nonEnd {V : Type*} {G : SignedSimpleGraph V}
    (hS : ∀ s₁ s₂ : TadpoleShape, ¬ G.ContainsTemplate (sumTemplate s₁ s₂))
    {s₁ s₂ : TadpoleShape} {ψ₁ : TadpoleVert s₁ → V} {ψ₂ : TadpoleVert s₂ → V}
    (hT₁ : G.MatchesTemplate (tadpoleTemplate s₁) ψ₁)
    (hT₂ : G.MatchesTemplate (tadpoleTemplate s₂) ψ₂)
    (hz_not : ψ₁ (tadpoleEnd s₁) ∉ Set.range ψ₂)
    (hdisj_nonEnd : ∀ u v, u ≠ tadpoleEnd s₁ → v ≠ tadpoleEnd s₂ →
      ψ₁ u ≠ ψ₂ v ∧ ¬ G.Adj (ψ₁ u) (ψ₂ v))
    (hex : ∃ v : TadpoleVert s₂, v ≠ tadpoleEnd s₂ ∧ G.Adj (ψ₁ (tadpoleEnd s₁)) (ψ₂ v)) :
    ∃ h ∈ ({tadpoleW s₂, tadpoleY s₂, tadpoleZ s₂} : Set (TadpoleVert s₂)),
      G.Adj (ψ₁ (tadpoleEnd s₁)) (ψ₂ h) := by
  classical
  by_contra hno_head
  have hnh : ∀ a : Fin 3, ¬ G.Adj (ψ₁ (tadpoleEnd s₁)) (ψ₂ (.inl a)) := fun a hadj ↦ by
    fin_cases a; exacts [hno_head ⟨tadpoleW s₂, .inl rfl, hadj⟩,
      hno_head ⟨tadpoleY s₂, .inr (.inl rfl), hadj⟩,
      hno_head ⟨tadpoleZ s₂, .inr (.inr rfl), hadj⟩]
  obtain ⟨v₀, hv₀_ne, hv₀_adj⟩ := hex
  obtain ⟨i₀, rfl⟩ : ∃ i₀ : Fin s₂.len, v₀ = .inr i₀ := by
    rcases v₀ with a | i; exacts [absurd hv₀_adj (hnh a), ⟨i, rfl⟩]
  let F := Finset.univ.filter (fun i : Fin s₂.len ↦ G.Adj (ψ₁ (tadpoleEnd s₁)) (ψ₂ (.inr i)))
  have hFne : F.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀_adj⟩⟩
  let m := F.max' hFne; have hm_adj := (Finset.mem_filter.mp (Finset.max'_mem F hFne)).2
  let s₂' := truncateTadpole s₂ m.val m.isLt; let ψ₂' := ψ₂ ∘ truncateTadpoleVert s₂ m.val m.isLt
  have htr_ne : ∀ w : TadpoleVert s₂', truncateTadpoleVert s₂ m.val m.isLt w ≠ tadpoleEnd s₂ := by
    rintro (a | j); · rw [truncateTadpoleVert_inl, tadpoleEnd_def]; simp
    · obtain ⟨_, heq⟩ := truncateTadpoleVert_inr_val s₂ m.val m.isLt j
      have hm_pos : 1 ≤ m.val := Nat.le_trans (Nat.pos_of_ne_zero fun h0 ↦
        hv₀_ne (by rw [tadpoleEnd_def]; exact congrArg Sum.inr (Fin.ext h0)))
        (Fin.le_def.mp (Finset.le_max' F i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀_adj⟩)))
      rw [heq, tadpoleEnd_def]; simp only [ne_eq, Sum.inr.injEq, Fin.ext_iff]; omega
  have hT₂'' := prepend_one_matches (truncateTadpole_matchesTemplate hT₂ m.val m.isLt)
    (fun _ heq ↦ hz_not ⟨_, heq.symm⟩)
    (by change G.Adj (ψ₂ (truncateTadpoleVert s₂ m.val m.isLt (tadpoleEnd s₂'))) _
        rw [truncateTadpoleVert_end]; exact hm_adj.symm)
    fun w hw hadj ↦ by
      change G.Adj (ψ₁ (tadpoleEnd s₁)) (ψ₂ (truncateTadpoleVert s₂ m.val m.isLt w)) at hadj
      rcases w with a | j
      · rw [truncateTadpoleVert_inl] at hadj; exact hnh a hadj
      · have hj_pos : 1 ≤ j.val := Nat.pos_of_ne_zero fun h0 ↦
          hw (by rw [tadpoleEnd_def]; exact congrArg Sum.inr (Fin.ext h0))
        obtain ⟨hlt, heq⟩ := truncateTadpoleVert_inr_val s₂ m.val m.isLt j; rw [heq] at hadj
        have hle := Fin.le_def.mp (Finset.le_max' F ⟨m.val + j.val, hlt⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩))
        change m.val + j.val ≤ m.val at hle; omega
  exact hS s₁ (prependTadpoleShape s₂' 1) (containsTemplate_sum_of_disjoint hT₁ hT₂''
    (prependTadpoleVert_end_of_pos s₂' one_pos (fun _ ↦ ψ₁ (tadpoleEnd s₁)) ψ₂').symm
    (fun u v hu hv ↦ let ⟨w', hw'⟩ := prepend_one_nonEnd_eq _ ψ₂' hv
      hw' ▸ (hdisj_nonEnd u _ hu (htr_ne w')).1)
    (fun u v hu hv ↦ let ⟨w', hw'⟩ := prepend_one_nonEnd_eq _ ψ₂' hv
      hw' ▸ (hdisj_nonEnd u _ hu (htr_ne w')).2))

private lemma sum_of_neg_w_end {V : Type*} {G : SignedSimpleGraph V} {A B : Set V}
    (hS : ∀ s₁ s₂ : TadpoleShape, ¬ G.ContainsTemplate (sumTemplate s₁ s₂))
    (hAB : G.IsSignedBigraphWith A B) {s₁ s₂ : TadpoleShape}
    {ψ₁ : TadpoleVert s₁ → V} {ψ₂ : TadpoleVert s₂ → V}
    (hT₁ : G.MatchesTemplate (tadpoleTemplate s₁) ψ₁)
    (hT₂ : G.MatchesTemplate (tadpoleTemplate s₂) ψ₂) (hdisj : ∀ a b, ψ₁ a ≠ ψ₂ b)
    (hnocross : ∀ a b, a ≠ tadpoleEnd s₁ → b ≠ tadpoleEnd s₂ → ¬ G.Adj (ψ₁ a) (ψ₂ b))
    (hneck_iso : ∀ a, a ≠ tadpoleEnd s₁ → ¬ G.Adj (ψ₁ a) (ψ₂ (tadpoleNeck s₂)))
    (hadj₁_neck : G.Adj (ψ₁ (tadpoleEnd s₁)) (ψ₂ (tadpoleNeck s₂)))
    (hneg : G.NegAdj (ψ₁ (tadpoleEnd s₁)) (ψ₂ (tadpoleW s₂))) : False := by
  obtain ⟨ψ', hT', hend', hmem'⟩ := matchesTemplate_sW3_of_neg_w hAB hT₂
    (fun ⟨b, hb⟩ ↦ hdisj (tadpoleEnd s₁) b hb.symm) hadj₁_neck hneg
  refine hS s₁ sW3 (containsTemplate_sum_of_disjoint hT₁ hT' hend'.symm
    (fun u v _ hv ↦ ?_) (fun u v hu hv ↦ ?_))
  · rcases hmem' v hv with h | h | h | h <;> exact h ▸ hdisj u _
  · rcases hmem' v hv with h | h | h | h
    exacts [h ▸ hneck_iso u hu, h ▸ hnocross u _ hu (tadpoleW_ne_end s₂),
      h ▸ hnocross u _ hu (tadpoleY_ne_end s₂), h ▸ hnocross u _ hu (tadpoleZ_ne_end s₂)]

private lemma neg_w_contra {V : Type*} {G : SignedSimpleGraph V} {A B : Set V}
    (hS : ∀ s₁ s₂ : TadpoleShape, ¬ G.ContainsTemplate (sumTemplate s₁ s₂))
    (hAB : G.IsSignedBigraphWith A B) {s₁ s₂ : TadpoleShape} (xxAdj : Bool)
    {ψ₁ : TadpoleVert s₁ → V} {ψ₂ : TadpoleVert s₂ → V}
    (hT₁ : G.MatchesTemplate (tadpoleTemplate s₁) ψ₁)
    (hT₂ : G.MatchesTemplate (tadpoleTemplate s₂) ψ₂)
    (hend₂ : if xxAdj then ψ₂ (tadpoleEnd s₂) ∈ B else ψ₂ (tadpoleEnd s₂) ∈ A)
    (hdisj : ∀ a b, ψ₁ a ≠ ψ₂ b)
    (hnocross : ∀ a b, a ≠ tadpoleEnd s₁ → b ≠ tadpoleEnd s₂ → ¬ G.Adj (ψ₁ a) (ψ₂ b))
    (hbB : ψ₂ (tadpoleW s₂) ∈ B) (hnot : ¬ (s₂.isW1 = true ∧ xxAdj = true))
    (hneck_adj : ψ₂ (tadpoleNeck s₂) ∈ B → G.Adj (ψ₁ (tadpoleEnd s₁)) (ψ₂ (tadpoleNeck s₂)))
    (hneg : G.NegAdj (ψ₁ (tadpoleEnd s₁)) (ψ₂ (tadpoleW s₂))) : False := by
  have hnb : 2 ≤ s₂.len ∧ ψ₂ (tadpoleNeck s₂) ∈ B := by
    cases hx : xxAdj
    · have hp := tadpole_mem_part hAB hT₂ (by simpa [hx] using hend₂)
      have hl2 : 2 ≤ s₂.len := by
        by_contra hlt; have h1 : s₂.len = 1 := by have := s₂.len_pos; omega
        have hpw := (hp _).2.mp hbB; simp [tadpolePart_w, h1] at hpw
      exact ⟨hl2, (hp _).2.mpr (by simpa [tadpolePart_w] using (hp _).2.mp hbB)⟩
    · by_cases hl : s₂.len < 2
      · have h1 : s₂.len = 1 := by have := s₂.len_pos; omega
        refine absurd ⟨?_, hx⟩ hnot; rw [TadpoleShape.isW1_iff]; refine ⟨?_, h1⟩
        cases ht : s₂.isType2
        · exact rfl
        · exact absurd (s₂.type2_ge ht) (by omega)
      · have hp₂ := tadpole_mem_part hAB.symm hT₂ (by simpa [hx] using hend₂)
        exact ⟨by omega, (hp₂ _).1.mpr (by simpa [tadpolePart_w] using (hp₂ _).1.mp hbB)⟩
  exact sum_of_neg_w_end hS hAB hT₁ hT₂ hdisj hnocross
    (fun u hu ↦ hnocross u _ hu (tadpoleNeck_ne_end_of_le hnb.1)) (hneck_adj hnb.2) hneg

/-- Contradiction in an `ℱ`-free signed bigraph from two disjoint tadpoles with no non-end
cross-edges whose end vertices are adjacent to all opposite-part vertices of the other tadpole
with positive sign except possibly at `w`. -/
theorem contra_of_complete_except_w {V : Type*} {G : SignedSimpleGraph V} (hF : IsCalFFree G)
    {A B : Set V} (hAB : G.IsSignedBigraphWith A B) {s₁ s₂ : TadpoleShape} (xxAdj : Bool)
    {ψ₁ : TadpoleVert s₁ → V} {ψ₂ : TadpoleVert s₂ → V}
    (hT₁ : G.MatchesTemplate (tadpoleTemplate s₁) ψ₁)
    (hT₂ : G.MatchesTemplate (tadpoleTemplate s₂) ψ₂) (hend₁ : ψ₁ (tadpoleEnd s₁) ∈ A)
    (hend₂ : if xxAdj then ψ₂ (tadpoleEnd s₂) ∈ B else ψ₂ (tadpoleEnd s₂) ∈ A)
    (hdisj : ∀ a b, ψ₁ a ≠ ψ₂ b)
    (hnocross : ∀ a b, a ≠ tadpoleEnd s₁ → b ≠ tadpoleEnd s₂ → ¬ G.Adj (ψ₁ a) (ψ₂ b))
    (hadj₁ : ∀ b : TadpoleVert s₂, ψ₂ b ∈ B → G.Adj (ψ₁ (tadpoleEnd s₁)) (ψ₂ b) ∧
      (b ≠ tadpoleW s₂ → G.PosAdj (ψ₁ (tadpoleEnd s₁)) (ψ₂ b)))
    (hadj₂ : ∀ a : TadpoleVert s₁, (if xxAdj then ψ₁ a ∈ A else ψ₁ a ∈ B) →
      G.Adj (ψ₁ a) (ψ₂ (tadpoleEnd s₂)) ∧
      (a ≠ tadpoleW s₁ → G.PosAdj (ψ₁ a) (ψ₂ (tadpoleEnd s₂)))) : False := by
  refine hF.2.2.2.2.2.2.2.2.2 s₁ s₂ xxAdj (containsTemplate_join_of_disjoint hAB xxAdj
    hT₁ hT₂ hend₁ hend₂ hdisj hnocross (fun b hbB ↦ ⟨(hadj₁ b hbB).1, fun hnot ↦ ?_⟩)
    (fun a ha ↦ ⟨(hadj₂ a ha).1, fun hnot ↦ ?_⟩))
  · by_cases hbw : b = tadpoleW s₂
    · subst hbw; refine posAdj_of_adj_not_neg (hadj₁ _ hbB).1 fun hneg ↦
        neg_w_contra hF.2.2.2.2.2.2.2.2.1 hAB xxAdj hT₁ hT₂ hend₂ hdisj hnocross hbB
          (fun ⟨h1, h2⟩ ↦ hnot ⟨h1, h2, rfl⟩) (fun hn ↦ (hadj₁ _ hn).1) hneg
    · exact (hadj₁ b hbB).2 hbw
  · by_cases haw : a = tadpoleW s₁
    · subst haw; refine posAdj_of_adj_not_neg (hadj₂ _ ha).1 fun hneg ↦ ?_
      cases hx : xxAdj <;> simp only [hx, Bool.false_eq_true, ↓reduceIte] at ha hend₂
      · exact neg_w_contra hF.2.2.2.2.2.2.2.2.1 hAB false hT₂ hT₁ hend₁
          (fun a b ↦ (hdisj b a).symm) (fun a b ha' hb' h ↦ hnocross b a hb' ha' h.symm)
          ha (by simp) (fun hn ↦ (hadj₂ _ (by simpa [hx] using hn)).1.symm) hneg.symm
      · exact neg_w_contra hF.2.2.2.2.2.2.2.2.1 hAB.symm true hT₂ hT₁ hend₁
          (fun a b ↦ (hdisj b a).symm) (fun a b ha' hb' h ↦ hnocross b a hb' ha' h.symm)
          ha (fun ⟨h1, _⟩ ↦ hnot ⟨h1, hx, rfl⟩)
          (fun hn ↦ (hadj₂ _ (by simpa [hx] using hn)).1.symm) hneg.symm
    · exact (hadj₂ a ha).2 haw

/-- When `ψ₁ (tadpoleEnd s₁) ∈ A` is connected to `ψ₂ (tadpoleEnd s₂)` directly or via an isolated
common neighbor and is adjacent to a non-end of `ψ₂`, it is positively adjacent to every `B`-vertex
of `ψ₂` (given `hend_pos` when `ψ₂ (tadpoleEnd s₂) ∈ B`). -/
theorem complete_pos_of_adj_nonEnd {V : Type*} {G : SignedSimpleGraph V} (hF : IsCalFFree G)
    {A B : Set V} (hAB : G.IsSignedBigraphWith A B) (huniv : A ∪ B = Set.univ)
    {s₁ s₂ : TadpoleShape} {ψ₁ : TadpoleVert s₁ → V} {ψ₂ : TadpoleVert s₂ → V}
    (hT₁ : G.MatchesTemplate (tadpoleTemplate s₁) ψ₁)
    (hT₂ : G.MatchesTemplate (tadpoleTemplate s₂) ψ₂) (hdisj : ∀ a b, ψ₁ a ≠ ψ₂ b)
    (hnocross : ∀ a b, a ≠ tadpoleEnd s₁ → b ≠ tadpoleEnd s₂ → ¬ G.Adj (ψ₁ a) (ψ₂ b))
    (hend₂_no : ∀ a, a ≠ tadpoleEnd s₁ → ¬ G.Adj (ψ₁ a) (ψ₂ (tadpoleEnd s₂)))
    (hend₁ : ψ₁ (tadpoleEnd s₁) ∈ A)
    (hconn : G.Adj (ψ₂ (tadpoleEnd s₂)) (ψ₁ (tadpoleEnd s₁)) ∨
      ∃ u : V, G.Adj (ψ₂ (tadpoleEnd s₂)) u ∧ G.Adj (ψ₁ (tadpoleEnd s₁)) u ∧
        ∀ v : TadpoleVert s₂, v ≠ tadpoleEnd s₂ → ¬ G.Adj u (ψ₂ v))
    (hex : ∃ b, b ≠ tadpoleEnd s₂ ∧ G.Adj (ψ₁ (tadpoleEnd s₁)) (ψ₂ b))
    (hend_pos : ψ₂ (tadpoleEnd s₂) ∈ B → G.PosAdj (ψ₁ (tadpoleEnd s₁)) (ψ₂ (tadpoleEnd s₂))) :
    ∀ b : TadpoleVert s₂, ψ₂ b ∈ B → G.PosAdj (ψ₁ (tadpoleEnd s₁)) (ψ₂ b) := by
  have hhead := head_adj_of_adj_nonEnd hF.2.2.2.2.2.2.2.2.1 hT₁ hT₂
    (fun ⟨b, hb⟩ ↦ hdisj (tadpoleEnd s₁) b hb.symm)
    (fun a b ha hb ↦ ⟨hdisj a b, hnocross a b ha hb⟩) hex
  intro b hbB
  by_cases hbe : b = tadpoleEnd s₂
  · subst hbe; exact hend_pos hbB
  · have hext := tadpole_extension_of_adj_head hF hAB huniv hT₂
      (fun ⟨v, hv⟩ ↦ hdisj _ v hv.symm) hconn hhead (.inl ⟨hend₁, hbB⟩)
    refine posAdj_of_adj_not_neg hext.1 fun hneg ↦ ?_
    have hbw : b = tadpoleW s₂ := by_contra fun hnw ↦ hneg.not_posAdj (hext.2 hbe hnw)
    subst hbw
    have hneckB : ψ₂ (tadpoleNeck s₂) ∈ B :=
      hAB.mem_of_mem_adj (hAB.mem_of_mem_adj' hbB ((hT₂.2.1 _ _).mp (tadpole_adj_w_y s₂)).symm)
        ((hT₂.2.1 _ _).mp (tadpole_adj_neck_y s₂)).symm
    have hneck_adj : G.Adj (ψ₁ (tadpoleEnd s₁)) (ψ₂ (tadpoleNeck s₂)) := by
      by_cases hn : tadpoleNeck s₂ = tadpoleEnd s₂
      · rw [hn]; rcases hconn with hadj | ⟨u, hu2, hu1, _⟩
        · exact hadj.symm
        · have hneckB' : ψ₂ (tadpoleEnd s₂) ∈ B := by simpa [hn] using hneckB
          exact absurd (hAB.mem_of_mem_adj hend₁ hu1)
            (Set.disjoint_left.mp hAB.disjoint (hAB.mem_of_mem_adj' hneckB' hu2.symm))
      · exact (tadpole_extension_of_adj_head hF hAB huniv hT₂
          (fun ⟨v, hv⟩ ↦ hdisj _ v hv.symm) hconn hhead (.inl ⟨hend₁, hneckB⟩)).1
    exact sum_of_neg_w_end hF.2.2.2.2.2.2.2.2.1 hAB hT₁ hT₂ hdisj hnocross
      (fun a ha ↦ if hn : tadpoleNeck s₂ = tadpoleEnd s₂ then hn ▸ hend₂_no a ha
        else hnocross a _ ha hn) hneck_adj hneg

/-- Contradiction from an `S`-free signed graph when prepending a single vertex produces a
sum of two induced tadpoles. -/
theorem sum_of_prepend_one_contra {V : Type*} {G : SignedSimpleGraph V}
    (hS : ∀ a b : TadpoleShape, ¬ G.ContainsTemplate (sumTemplate a b))
    {s₁ s₂ : TadpoleShape} {φ₁ : TadpoleVert s₁ → V} {ψ₂' : TadpoleVert s₂ → V}
    {u : V} (hT₁ : G.MatchesTemplate (tadpoleTemplate s₁) φ₁)
    (hT₂' : G.MatchesTemplate (tadpoleTemplate s₂) ψ₂')
    (hend₂' : ψ₂' (tadpoleEnd s₂) = u) (hu_not₁ : ∀ a, u ≠ φ₁ a)
    (hdisj_pre : ∀ a b, b ≠ tadpoleEnd s₂ → φ₁ a ≠ ψ₂' b)
    (hnocross_pre : ∀ a b, b ≠ tadpoleEnd s₂ → ¬ G.Adj (φ₁ a) (ψ₂' b))
    (hu_end₁ : G.Adj (φ₁ (tadpoleEnd s₁)) u)
    (hu_no₁ : ∀ a, a ≠ tadpoleEnd s₁ → ¬ G.Adj u (φ₁ a)) : False :=
  hS (prependTadpoleShape s₁ 1) s₂ (containsTemplate_sum_of_disjoint
    (prepend_one_matches hT₁ hu_not₁ hu_end₁ hu_no₁) hT₂'
    ((prependTadpoleVert_end_of_pos s₁ one_pos _ _).trans hend₂'.symm)
    (fun _ b _ hb ↦ let ⟨a', ha'⟩ := prepend_one_nonEnd_eq u φ₁ ‹_›; ha' ▸ hdisj_pre a' b hb)
    (fun _ b _ hb ↦ let ⟨a', ha'⟩ := prepend_one_nonEnd_eq u φ₁ ‹_›; ha' ▸ hnocross_pre a' b hb))

end TemplateCombinators

section ChordlessBridge

/-- Extracts a shortest chordless path between start and stop predicates through `Pmid`. -/
theorem exists_shortest_walk_to_target {W V : Type*} {G₀ : SimpleGraph W}
    {G : SignedSimpleGraph V} (f : W → V) (hf_iff : ∀ a b : W, G₀.Adj a b ↔ G.Adj (f a) (f b))
    {Pstart Pmid Pstop : W → Prop} (hex : ∃ (a b : W) (q : G₀.Walk a b),
      Pstart a ∧ (∀ v ∈ q.support, Pmid v) ∧ Pstop b) :
    ∃ (n : ℕ) (p : Fin (n + 1) → W),
      Pstart (p ⟨0, Nat.zero_lt_succ n⟩) ∧ Pstop (p ⟨n, Nat.lt_succ_self n⟩) ∧
      (∀ i : Fin (n + 1), Pmid (p i)) ∧ Function.Injective p ∧
      (∀ (i : Fin (n + 1)) (hi : i.val + 1 < n + 1),
        G.Adj (f (p i)) (f (p ⟨i.val + 1, hi⟩))) ∧
      (∀ i j : Fin (n + 1), i.val + 1 < j.val → ¬ G.Adj (f (p i)) (f (p j))) ∧
      (∀ i : Fin (n + 1), 0 < i.val → ¬ Pstart (p i)) ∧
      (∀ i : Fin (n + 1), i.val < n → ¬ Pstop (p i)) := by
  classical
  let Q : ℕ → Prop := fun n ↦ ∃ (a b : W) (q : G₀.Walk a b),
    Pstart a ∧ (∀ v ∈ q.support, Pmid v) ∧ Pstop b ∧ q.length = n
  have hQ : ∃ n, Q n := let ⟨a, b, q, h1, h2, h3⟩ := hex; ⟨q.length, a, b, q, h1, h2, h3, rfl⟩
  obtain ⟨a, b, q, hst, hmid, hsp, hqlen⟩ := Nat.find_spec hQ
  have hmin : ∀ {a' b' : W} (q' : G₀.Walk a' b'),
      Pstart a' → (∀ v ∈ q'.support, Pmid v) → Pstop b' → q.length ≤ q'.length :=
    fun q' h1 h2 h3 ↦ hqlen ▸ Nat.find_min' hQ ⟨_, _, q', h1, h2, h3, rfl⟩
  have hsup_take : ∀ m x, x ∈ (q.take m).support → Pmid x := fun m x hx ↦
    hmid x (List.mem_of_mem_take (Walk.support_take q m ▸ hx))
  have hsup_drop : ∀ m x, x ∈ (q.drop m).support → Pmid x := fun m x hx ↦
    hmid x (by rw [Walk.drop_support_eq_support_drop_min] at hx; exact List.mem_of_mem_drop hx)
  let n := q.length; let p : Fin (n + 1) → W := fun i ↦ q.getVert i.val
  have hinj : Function.Injective p := by
    intro i j hij; by_contra hne; wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne)
        (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hne)))
    have hle := hmin ((q.take i.val).append ((q.drop j.val).copy hij.symm rfl)) hst (fun x hx ↦ by
      rw [Walk.mem_support_append_iff] at hx
      exact hx.elim (hsup_take _ _) fun h2 ↦ hsup_drop _ _ (Walk.support_copy _ _ _ ▸ h2)) hsp
    rw [Walk.length_append, Walk.length_copy, Walk.take_length, Walk.drop_length,
      Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)] at hle; have := j.isLt; omega
  refine ⟨n, p, by simpa [p] using hst, by simpa [p, n] using hsp,
    fun i ↦ hmid _ (q.getVert_mem_support i.val), hinj,
    fun i hi ↦ (hf_iff _ _).mp (q.adj_getVert_succ (Nat.lt_of_succ_lt_succ hi)),
    fun i j hij hadj ↦ ?_, fun i hi hst' ↦ ?_, fun i hi hsp' ↦ ?_⟩
  · have hle := hmin (((q.take i.val).concat (show G₀.Adj (q.getVert i.val) (q.getVert j.val)
      from (hf_iff _ _).mpr hadj)).append (q.drop j.val)) hst (fun x hx ↦ by
      rw [Walk.mem_support_append_iff] at hx
      rcases hx with h1 | h2
      · rcases List.mem_append.mp (Walk.support_concat _ _ ▸ h1) with h1' | h2'
        exacts [hsup_take _ _ h1',
          (List.mem_singleton.mp h2').symm ▸ hmid _ (q.getVert_mem_support _)]
      · exact hsup_drop _ _ h2) hsp
    rw [Walk.length_append, Walk.length_concat, Walk.take_length, Walk.drop_length,
      Nat.min_eq_left (by have := j.isLt; omega)] at hle; have := j.isLt; omega
  · have hle := hmin (q.drop i.val) hst' (fun x hx ↦ hsup_drop _ _ hx) hsp
    rw [Walk.drop_length] at hle; omega
  · have hle := hmin (q.take i.val) hst (fun x hx ↦ hsup_take _ _ hx) hsp'
    rw [Walk.take_length, Nat.min_eq_left hi.le] at hle; omega

private lemma exists_shortest_tadpole_walk_to_adj {V : Type*} {G : SignedSimpleGraph V}
    {s : TadpoleShape} {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    {z : V} (hex : ∃ w : TadpoleVert s, w ≠ tadpoleEnd s ∧ G.Adj z (φ w)) :
    ∃ (d : ℕ) (_ : 1 ≤ d) (qT : Fin (d + 1) → TadpoleVert s),
      qT ⟨0, Nat.zero_lt_succ d⟩ = tadpoleEnd s ∧
      (∀ k : Fin (d + 1), 1 ≤ k.val → qT k ≠ tadpoleEnd s) ∧ Function.Injective qT ∧
      (∀ (k : Fin (d + 1)) (hk : k.val + 1 < d + 1),
        G.Adj (φ (qT k)) (φ (qT ⟨k.val + 1, hk⟩))) ∧
      (∀ i j : Fin (d + 1), i.val + 1 < j.val → ¬ G.Adj (φ (qT i)) (φ (qT j))) ∧
      G.Adj z (φ (qT ⟨d, Nat.lt_succ_self d⟩)) ∧
      (∀ k : Fin (d + 1), 1 ≤ k.val → k.val < d → ¬ G.Adj z (φ (qT k))) := by
  let H₀ := (tadpoleTemplate s).toSimpleGraph
  have hreach : ∀ v : TadpoleVert s, H₀.Reachable (tadpoleEnd s) v := by
    have ht : ∀ (m : ℕ) (hm : m < s.len), H₀.Reachable (tadpoleEnd s) (.inr ⟨m, hm⟩) := by
      intro m; induction m with
      | zero => exact fun _ ↦ .refl _
      | succ m ih => exact fun hm ↦
          (ih (Nat.lt_of_succ_lt hm)).trans (Adj.reachable (tadpole_adj_tail s (.inl rfl)))
    have hneck := ht (s.len - 1) (Nat.sub_lt s.len_pos one_pos)
    rintro (a | ⟨i, hi⟩)
    · fin_cases a; exacts [(hneck.trans (Adj.reachable (tadpole_adj_neck_y s))).trans
        (Adj.reachable (tadpole_adj_w_y s).symm),
        hneck.trans (Adj.reachable (tadpole_adj_neck_y s)),
        hneck.trans (Adj.reachable (tadpole_adj_neck_z s))]
    · exact ht i hi
  obtain ⟨w₀, hw₀, hadj₀⟩ := hex; obtain ⟨q₀⟩ := hreach w₀
  obtain ⟨d, qT, hq0, hqd, _, hq_inj, hq_step, hq_chord, hq_nost, hq_nosp⟩ :=
    exists_shortest_walk_to_target (G₀ := H₀) φ hT.2.1
      (Pstart := fun v ↦ v = tadpoleEnd s) (Pmid := fun _ ↦ True)
      (Pstop := fun v ↦ v ≠ tadpoleEnd s ∧ G.Adj z (φ v))
      ⟨_, _, q₀, rfl, fun _ _ ↦ trivial, hw₀, hadj₀⟩
  exact ⟨d, Nat.pos_of_ne_zero fun h0 ↦ hqd.1 ((congrArg qT (Fin.ext h0)).trans hq0),
    qT, hq0, fun k hk h ↦ hq_nost k hk h, hq_inj, hq_step, hq_chord, hqd.2,
    fun k hk1 hkd had ↦ hq_nosp k hkd ⟨fun h ↦ hq_nost k hk1 h, had⟩⟩

private lemma not_C2k_of_cycle_join {V : Type*} {G : SignedSimpleGraph V}
    (hC : ∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k))
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (h6 : 6 ≤ m₁ + m₂) (heven : (m₁ + m₂) % 2 = 0)
    (P₁ : Fin m₁ → V) (P₂ : Fin m₂ → V)
    (hinj₁ : Function.Injective P₁) (hinj₂ : Function.Injective P₂) (hdisj : ∀ i j, P₁ i ≠ P₂ j)
    (hstep₁ : ∀ (i : Fin m₁) (hi : i.val + 1 < m₁), G.Adj (P₁ i) (P₁ ⟨i.val + 1, hi⟩))
    (hchord₁ : ∀ i j : Fin m₁, i.val + 1 < j.val → ¬ G.Adj (P₁ i) (P₁ j))
    (hstep₂ : ∀ (i : Fin m₂) (hi : i.val + 1 < m₂), G.Adj (P₂ i) (P₂ ⟨i.val + 1, hi⟩))
    (hchord₂ : ∀ i j : Fin m₂, i.val + 1 < j.val → ¬ G.Adj (P₂ i) (P₂ j))
    (h12 : G.Adj (P₁ ⟨m₁ - 1, by omega⟩) (P₂ ⟨0, by omega⟩))
    (h21 : G.Adj (P₂ ⟨m₂ - 1, by omega⟩) (P₁ ⟨0, by omega⟩))
    (hcross : ∀ i j, ¬ (i.val = m₁ - 1 ∧ j.val = 0) → ¬ (i.val = 0 ∧ j.val = m₂ - 1) →
      ¬ G.Adj (P₁ i) (P₂ j)) : False := by
  let k := (m₁ + m₂) / 2
  let f : Fin (2 * k) → V := fun t ↦
    if ht : t.val < m₁ then P₁ ⟨t.val, ht⟩ else P₂ ⟨t.val - m₁, by omega⟩
  refine hC k (by omega) (containsTemplate_C2k_of_nat_adj (by omega) f ?_ ?_ ?_)
  · intro i j hij; by_cases hi : i.val < m₁ <;> by_cases hj : j.val < m₁ <;>
      simp only [f, hi, hj, ↓reduceDIte] at hij
    exacts [Fin.ext (by simpa using congrArg Fin.val (hinj₁ hij)), absurd hij (hdisj _ _),
      absurd hij.symm (hdisj _ _),
      Fin.ext (by have := congrArg Fin.val (hinj₂ hij); dsimp at this; omega)]
  · intro i; have := i.isLt
    let nxt : Fin (2 * k) := ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
    change G.Adj (f i) (f nxt); rcases lt_trichotomy (i.val + 1) m₁ with h1 | h2 | h3
    · have hn : nxt.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [f, show i.val < m₁ by omega, show nxt.val < m₁ by omega, ↓reduceDIte]
      simpa [Fin.ext_iff, hn] using hstep₁ ⟨i.val, by omega⟩ h1
    · have hn : nxt.val = m₁ := by dsimp [nxt]; rw [h2, Nat.mod_eq_of_lt (by omega)]
      simp only [f, show i.val < m₁ by omega, show ¬ nxt.val < m₁ by omega, ↓reduceDIte]
      simpa [Fin.ext_iff, show i.val = m₁ - 1 by omega, hn] using h12
    · by_cases hlt : i.val + 1 < 2 * k
      · have hn : nxt.val = i.val + 1 := Nat.mod_eq_of_lt hlt
        simp only [f, show ¬ i.val < m₁ by omega, show ¬ nxt.val < m₁ by omega, ↓reduceDIte]
        exact (show (⟨i.val - m₁ + 1, by omega⟩ : Fin m₂) = ⟨nxt.val - m₁, by omega⟩ from
          Fin.ext (by dsimp; omega)) ▸ hstep₂ ⟨i.val - m₁, by omega⟩ (by dsimp; omega)
      · have hn : nxt.val = 0 := by
          dsimp [nxt]; rw [show i.val + 1 = 2 * k by omega, Nat.mod_self]
        simp only [f, show ¬ i.val < m₁ by omega, show nxt.val < m₁ by omega, ↓reduceDIte]
        simpa [Fin.ext_iff, hn, show i.val - m₁ = m₂ - 1 by omega] using h21
  · intro i j hij hne hclose; have := i.isLt; have := j.isLt
    by_cases hi : i.val < m₁ <;> by_cases hj : j.val < m₁ <;> simp only [f, hi, hj, ↓reduceDIte]
    · exact hchord₁ _ _ (by dsimp; omega)
    · refine hcross _ _ (fun ⟨ha, hb⟩ ↦ hne ?_) (fun ⟨ha, hb⟩ ↦ hclose ⟨ha, ?_⟩) <;>
        dsimp at ha hb <;> omega
    · omega
    · exact hchord₂ _ _ (by dsimp; omega)

private lemma bridge_contra_tail {V : Type*} {G : SignedSimpleGraph V}
    (hC : ∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k))
    {s : TadpoleShape} {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    {L d : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d) (P : Fin L → V) (hP_inj : Function.Injective P)
    (hP_disj : ∀ (i : Fin L) (w : TadpoleVert s), P i ≠ φ w)
    (hP_step : ∀ (i : Fin L) (hi : i.val + 1 < L), G.Adj (P i) (P ⟨i.val + 1, hi⟩))
    (hP_chord : ∀ i j : Fin L, i.val + 1 < j.val → ¬ G.Adj (P i) (P j))
    (hP_no_cross : ∀ (i : Fin L) (w : TadpoleVert s),
      i.val < L - 1 → w ≠ tadpoleEnd s → ¬ G.Adj (P i) (φ w))
    (qT : Fin (d + 1) → TadpoleVert s) (hq0 : qT ⟨0, Nat.zero_lt_succ d⟩ = tadpoleEnd s)
    (hq_ne : ∀ k : Fin (d + 1), 1 ≤ k.val → qT k ≠ tadpoleEnd s)
    (hq_inj : Function.Injective qT)
    (hq_step : ∀ (k : Fin (d + 1)) (hk : k.val + 1 < d + 1),
      G.Adj (φ (qT k)) (φ (qT ⟨k.val + 1, hk⟩)))
    (hq_chord : ∀ i j : Fin (d + 1), i.val + 1 < j.val → ¬ G.Adj (φ (qT i)) (φ (qT j)))
    (hPL_qd : G.Adj (P ⟨L - 1, by omega⟩) (φ (qT ⟨d, Nat.lt_succ_self d⟩)))
    (hPL_qmid : ∀ k : Fin (d + 1), 1 ≤ k.val → k.val < d →
      ¬ G.Adj (P ⟨L - 1, by omega⟩) (φ (qT k)))
    (hpar : ((L - 1) % 2 = 0 ∧ d % 2 = 0) ∨ ((L - 1) % 2 = 1 ∧ d % 2 = 1))
    {a : ℕ} (ha : a < L) (ha_even : a % 2 = 0) (hxa : G.Adj (φ (tadpoleEnd s)) (P ⟨a, ha⟩))
    (hno_after : ∀ k : Fin L, a < k.val → ¬ G.Adj (φ (tadpoleEnd s)) (P k))
    (hlen6 : 6 ≤ (L - a) + (d + 1)) : False :=
  not_C2k_of_cycle_join hC (by omega) (by omega) hlen6
    (by rcases hpar with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    (fun i : Fin (L - a) ↦ P ⟨a + i.val, by omega⟩)
    (fun i : Fin (d + 1) ↦ φ (qT ⟨d - i.val, by omega⟩))
    (fun _ _ hij ↦ Fin.ext (by have := congrArg Fin.val (hP_inj hij); dsimp at this; omega))
    (fun _ _ hij ↦ Fin.ext (by
      have := congrArg Fin.val (hq_inj (hT.1 hij)); dsimp at this; omega))
    (fun _ _ ↦ hP_disj _ _) (fun i _ ↦ hP_step ⟨a + i.val, by omega⟩ (by dsimp; omega))
    (fun _ _ hij ↦ hP_chord _ _ (by dsimp; omega))
    (fun i _ ↦ by
      have hlt : d - (i.val + 1) + 1 < d + 1 := by omega
      exact (show (⟨d - (i.val + 1) + 1, hlt⟩ : Fin (d + 1)) = ⟨d - i.val, by omega⟩ from
        Fin.ext (by dsimp; omega)) ▸ (hq_step ⟨d - (i.val + 1), by omega⟩ hlt).symm)
    (fun _ _ hij had ↦ hq_chord _ _ (by dsimp; omega) had.symm)
    (by simpa [show a + (L - a - 1) = L - 1 by omega] using hPL_qd)
    (by rw [show (⟨d - (d + 1 - 1), by omega⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩ from
          Fin.ext (by dsimp; omega), hq0,
        show (⟨a + 0, by omega⟩ : Fin L) = ⟨a, ha⟩ from Fin.ext (Nat.add_zero a)]; exact hxa)
    fun i j hnot1 hnot2 hadj ↦ by
      by_cases hjm : j.val = d
      · rw [show (⟨d - j.val, by omega⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩ from
          Fin.ext (by dsimp; omega), hq0] at hadj
        exact hno_after ⟨a + i.val, by omega⟩
          (by dsimp; by_contra h0; exact hnot2 ⟨by omega, hjm⟩) hadj.symm
      · by_cases hil : i.val = L - a - 1
        · exact hPL_qmid ⟨d - j.val, by omega⟩ (by dsimp; omega)
            (by dsimp; by_contra h0; exact hnot1 ⟨hil, by omega⟩)
            (by simpa [show a + i.val = L - 1 by omega] using hadj)
        · exact hP_no_cross ⟨a + i.val, by omega⟩
            (qT ⟨d - j.val, by omega⟩) (by dsimp; omega) (hq_ne _ (by dsimp; omega)) hadj

/-- Given an `ℱ`-free signed bigraph `G` with bipartition `(A, B)`, an induced tadpole `(s, φ)`
with `x := φ (tadpoleEnd s) ∈ B`, and an external chordless path `P : Fin L → V` (`2 ≤ L`) with
`P 0 ∈ A`, `PosAdj x (P 0)`, `P 0 .. P (L - 2)` non-adjacent to `φ '' {w ≠ end}`, and `P (L - 1)`
adjacent to a head of `φ`, `x` is positively adjacent to all `A`-vertices of `P`, and `P (L - 1)`
is adjacent to all opposite-part vertices of `φ` with positive sign except possibly `w`. -/
theorem chordless_bridge_pos_chords_and_ext {V : Type*} {G : SignedSimpleGraph V}
    (hF : IsCalFFree G)
    {A B : Set V} (hAB : G.IsSignedBigraphWith A B) (huniv : A ∪ B = Set.univ)
    {s : TadpoleShape} {φ : TadpoleVert s → V} (hT : G.MatchesTemplate (tadpoleTemplate s) φ)
    (hxB : φ (tadpoleEnd s) ∈ B) {L : ℕ} (hL : 2 ≤ L) (P : Fin L → V)
    (hP_inj : Function.Injective P) (hP_disj : ∀ (i : Fin L) (w : TadpoleVert s), P i ≠ φ w)
    (hP_step : ∀ (i : Fin L) (hi : i.val + 1 < L), G.Adj (P i) (P ⟨i.val + 1, hi⟩))
    (hP_chord : ∀ i j : Fin L, i.val + 1 < j.val → ¬ G.Adj (P i) (P j))
    (hP0_mem : P ⟨0, by omega⟩ ∈ A) (hP0_pos : G.PosAdj (φ (tadpoleEnd s)) (P ⟨0, by omega⟩))
    (hP_no_cross : ∀ (i : Fin L) (w : TadpoleVert s),
      i.val < L - 1 → w ≠ tadpoleEnd s → ¬ G.Adj (P i) (φ w))
    (hPL_head : ∃ h ∈ ({tadpoleW s, tadpoleY s, tadpoleZ s} : Set (TadpoleVert s)),
      G.Adj (P ⟨L - 1, by omega⟩) (φ h)) :
    (∀ i : Fin L, i.val % 2 = 0 → G.PosAdj (φ (tadpoleEnd s)) (P i)) ∧
    (∀ w : TadpoleVert s,
      ((P ⟨L - 1, by omega⟩ ∈ A ∧ φ w ∈ B) ∨ (P ⟨L - 1, by omega⟩ ∈ B ∧ φ w ∈ A)) →
      G.Adj (P ⟨L - 1, by omega⟩) (φ w) ∧
      (w ≠ tadpoleW s → G.PosAdj (P ⟨L - 1, by omega⟩) (φ w))) := by
  classical
  have hP_part := path_mem_part hAB P (by omega) hP0_mem hP_step
  rcases hPL_head with ⟨h₀, hh₀, hh₀_adj⟩
  have hh₀_ne : h₀ ≠ tadpoleEnd s := by
    rcases hh₀ with rfl | rfl | rfl
    exacts [tadpoleW_ne_end s, tadpoleY_ne_end s, tadpoleZ_ne_end s]
  obtain ⟨d, hd, qT, hq0, hq_ne, hq_inj, hq_step, hq_chord, hPL_qd, hPL_qmid⟩ :=
    exists_shortest_tadpole_walk_to_adj hT ⟨h₀, hh₀_ne, hh₀_adj⟩
  have hq_part := path_mem_part hAB.symm (fun k ↦ φ (qT k)) (Nat.zero_lt_succ d)
    (show φ (qT ⟨0, Nat.zero_lt_succ d⟩) ∈ B from hq0 ▸ hxB) hq_step
  have hpar : ((L - 1) % 2 = 0 ∧ d % 2 = 0) ∨ ((L - 1) % 2 = 1 ∧ d % 2 = 1) := by
    rcases Nat.mod_two_eq_zero_or_one (L - 1) with h0 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
    exacts [.inl ⟨h0, hd0⟩, absurd hPL_qd (not_adj_of_same_part hAB
        (.inl ⟨(hP_part _ (by omega)).1 h0, (hq_part d (by omega)).2 hd1⟩)),
      absurd hPL_qd (not_adj_of_same_part hAB
        (.inr ⟨(hP_part _ (by omega)).2 h1, (hq_part d (by omega)).1 hd0⟩)), .inr ⟨h1, hd1⟩]
  have contra_tail : ∀ (a : ℕ) (ha : a < L), a % 2 = 0 → G.Adj (φ (tadpoleEnd s)) (P ⟨a, ha⟩) →
      (∀ k : Fin L, a < k.val → ¬ G.Adj (φ (tadpoleEnd s)) (P k)) →
      6 ≤ (L - a) + (d + 1) → False := fun a ha h1 h2 h3 h4 ↦
    bridge_contra_tail hF.2.2.2.2.2.2.1 hT hL hd P hP_inj hP_disj hP_step hP_chord hP_no_cross
      qT hq0 hq_ne hq_inj hq_step hq_chord hPL_qd hPL_qmid hpar ha h1 h2 h3 h4
  have hall_adj : ∀ i : Fin L, i.val % 2 = 0 → G.Adj (φ (tadpoleEnd s)) (P i) := by
    intro i₀ hi₀_even; by_contra hnot₀
    let Bad := Finset.univ.filter fun i : Fin L ↦
      i.val % 2 = 0 ∧ ¬ G.Adj (φ (tadpoleEnd s)) (P i)
    have hBad_ne : Bad.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_even, hnot₀⟩⟩
    let imin := Bad.min' hBad_ne; have himin := Finset.mem_filter.mp (Finset.min'_mem Bad hBad_ne)
    have hi_even := himin.2.1; have hi_nadj := himin.2.2
    have hi2 : 2 ≤ imin.val := by
      have hne0 : imin.val ≠ 0 := fun h0 ↦
        hi_nadj ((show imin = (⟨0, by omega⟩ : Fin L) from Fin.ext h0) ▸ hP0_pos).adj
      omega
    have hadj_prev2 : G.Adj (φ (tadpoleEnd s)) (P ⟨imin.val - 2, by omega⟩) := by
      by_contra hn
      exact absurd (Fin.le_def.mp (Finset.min'_le Bad ⟨imin.val - 2, by omega⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, hn⟩))) (by dsimp; omega)
    let After := Finset.univ.filter (fun j : Fin L ↦ imin.val < j.val ∧
      G.Adj (φ (tadpoleEnd s)) (P j))
    by_cases hAf : After.Nonempty
    · let jmin := After.min' hAf; have hjmin := Finset.mem_filter.mp (Finset.min'_mem After hAf)
      have hij_lt := hjmin.2.1; have hj_adj := hjmin.2.2
      have hj_even : jmin.val % 2 = 0 := by
        by_contra hodd
        exact not_adj_of_same_part hAB (.inr ⟨hxB, (hP_part jmin.val jmin.isLt).2 (by omega)⟩)
          hj_adj
      exact not_C2k_of_cycle_join hF.2.2.2.2.2.2.1 (by omega) le_rfl (by omega) (by omega)
        (fun t : Fin (jmin.val - (imin.val - 2) + 1) ↦ P ⟨imin.val - 2 + t.val, by omega⟩)
        (fun _ : Fin 1 ↦ φ (tadpoleEnd s))
        (fun _ _ hab ↦ Fin.ext (by have := congrArg Fin.val (hP_inj hab); dsimp at this; omega))
        (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ hP_disj _ _)
        (fun t _ ↦ hP_step ⟨imin.val - 2 + t.val, by omega⟩ (by dsimp; omega))
        (fun _ _ hab ↦ hP_chord _ _ (by dsimp; omega)) (fun _ h ↦ by exfalso; omega)
        (fun _ _ h ↦ by exfalso; omega)
        (by dsimp only; rw [show (⟨imin.val - 2 + (jmin.val - (imin.val - 2) + 1 - 1),
              by omega⟩ : Fin L) = jmin from Fin.ext (by dsimp; omega)]; exact hj_adj.symm)
        hadj_prev2 fun t _ hnot1 hnot2 hadj ↦ by
          have := t.isLt; dsimp at hnot1
          have ht_pos : 0 < t.val := by by_contra ht0; exact hnot2 ⟨by omega, by omega⟩
          have hkL : imin.val - 2 + t.val < L := by omega
          rcases (by omega : t.val = 1 ∨ t.val = 2 ∨ 3 ≤ t.val) with ht1 | ht2 | ht3
          · exact not_adj_of_same_part hAB (.inr ⟨hxB, (hP_part _ hkL).2 (by omega)⟩) hadj.symm
          · rw [show (⟨imin.val - 2 + t.val, hkL⟩ : Fin L) = imin from Fin.ext (by dsimp; omega)]
              at hadj; exact hi_nadj hadj.symm
          · have hle := Fin.le_def.mp (Finset.min'_le After ⟨imin.val - 2 + t.val, hkL⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, hadj.symm⟩))
            dsimp at hle; omega
    · refine contra_tail (imin.val - 2) (by omega) (by omega) hadj_prev2 (fun m hm had ↦ ?_)
        (by rcases hpar with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      rcases (by omega : m.val = imin.val - 1 ∨ m.val = imin.val ∨ imin.val < m.val) with
        hm1 | h_eq | hgt
      · exact not_adj_of_same_part hAB (.inr ⟨hxB, (hP_part _ m.isLt).2 (by omega)⟩) had
      · rw [Fin.ext h_eq] at had; exact hi_nadj had
      · exact hAf ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, had⟩⟩
  have hd_small : ((L - 1) % 2 = 1 → d = 1) ∧ ((L - 1) % 2 = 0 → d = 2) := by
    refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
    · have hd_odd := (hpar.resolve_left (by omega)).2; by_contra hne1
      exact contra_tail (L - 2) (by omega) (by omega)
        (hall_adj ⟨L - 2, by omega⟩ (by dsimp; omega))
        (fun m hm ↦ (show m = ⟨L - 1, by omega⟩ from
          Fin.ext (by have := m.isLt; change L - 2 < m.val at hm; dsimp; omega)) ▸
          not_adj_of_same_part hAB (.inr ⟨hxB, (hP_part (L - 1) (by omega)).2 h1⟩)) (by omega)
    · have hd_even := (hpar.resolve_right (by omega)).2; by_contra hne2
      exact contra_tail (L - 1) (by omega) h0 (hall_adj ⟨L - 1, by omega⟩ h0)
        (fun m hm ↦ by exfalso; have := m.isLt; change L - 1 < m.val at hm; omega) (by omega)
  have hall_pos : ∀ i : Fin L, i.val % 2 = 0 → G.PosAdj (φ (tadpoleEnd s)) (P i) := by
    intro i hi_even; by_cases hi0 : i.val = 0
    · exact (Fin.ext hi0 : i = ⟨0, by omega⟩) ▸ hP0_pos
    · have hi2 : 2 ≤ i.val := by omega
      refine posAdj_of_adj_not_neg (hall_adj i hi_even) fun hneg ↦ ?_
      have hiL := i.isLt
      let x0 := P ⟨i.val - 2, by omega⟩; let x1 := P i; let y0 := P ⟨i.val - 1, by omega⟩
      have hadj_00 : G.Adj x0 y0 := by
        simpa [x0, y0, show i.val - 2 + 1 = i.val - 1 by omega] using
          hP_step ⟨i.val - 2, by omega⟩ (by dsimp; omega)
      have hadj_01 := (hall_adj ⟨i.val - 2, by omega⟩ (by dsimp; omega)).symm
      have hadj_10 : G.Adj x1 y0 := by
        simpa [x1, y0, show i.val - 1 + 1 = i.val by omega] using
          (hP_step ⟨i.val - 1, by omega⟩ (by dsimp; omega)).symm
      have hp_ne : ∀ a b : Fin L, a.val ≠ b.val → P a ≠ P b :=
        fun a b h heq ↦ h (congrArg Fin.val (hP_inj heq))
      have mkD : ∀ {x2 y1 : V}, x2 ∈ A → y1 ∈ B → x0 ≠ x2 → x1 ≠ x2 →
          y0 ≠ y1 → φ (tadpoleEnd s) ≠ y1 → ¬ G.Adj x0 y1 → ¬ G.Adj y0 x2 →
          G.Adj x1 y1 → G.Adj x2 (φ (tadpoleEnd s)) → G.Adj x2 y1 → False :=
        fun hx2 hy1 h02 h12 hy01 h1e hn01 hn20 h_11 h_2e h_21 ↦
          hF.2.2.2.2.2.2.2.1 (containsTemplate_D_of hAB
            ((hP_part (i.val - 2) (by omega)).1 (by omega)) ((hP_part i.val hiL).1 hi_even) hx2
            ((hP_part (i.val - 1) (by omega)).2 (by omega)) hxB hy1
            (hp_ne _ _ (by dsimp; omega)) h02 h12 (hP_disj _ _) hy01 h1e
            hn01 (fun h ↦ hn20 h.symm) hneg.symm hadj_00 hadj_01 hadj_10 h_11 h_2e h_21)
      by_cases hcase1 : i.val + 2 < L
      · exact mkD ((hP_part (i.val + 2) hcase1).1 (by omega))
          ((hP_part (i.val + 1) (by omega)).2 (by omega)) (hp_ne _ _ (by dsimp; omega))
          (hp_ne _ _ (by dsimp; omega)) (hp_ne _ _ (by dsimp; omega)) (hP_disj _ _).symm
          (hP_chord _ _ (by dsimp; omega)) (hP_chord _ _ (by dsimp; omega))
          (hP_step i (by omega)) (hall_adj ⟨i.val + 2, hcase1⟩ (by dsimp; omega)).symm
          (hP_step ⟨i.val + 1, by omega⟩ hcase1).symm
      · by_cases hcase2 : i.val + 2 = L
        · have hd1 : d = 1 := hd_small.1 (by omega); let q1 : Fin (d + 1) := ⟨1, by omega⟩
          exact mkD ((hq_part 1 (by omega)).2 rfl) ((hP_part (i.val + 1) (by omega)).2 (by omega))
            (hP_disj _ _) (hP_disj _ _) (hp_ne _ _ (by dsimp; omega)) (hP_disj _ _).symm
            (hP_chord _ _ (by dsimp; omega))
            (hP_no_cross ⟨i.val - 1, by omega⟩ (qT q1) (by dsimp; omega) (hq_ne q1 le_rfl))
            (hP_step i (by omega))
            (hq0 ▸ (hq_step ⟨0, Nat.zero_lt_succ d⟩ (by dsimp; omega)).symm)
            (by simpa [q1, show (⟨i.val + 1, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ from
                Fin.ext (by dsimp; omega),
              show (⟨1, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ from
                Fin.ext hd1.symm] using hPL_qd.symm)
        · have hi_last : i.val + 1 = L := by omega
          have hd2 : d = 2 := hd_small.2 (by omega)
          let q1 : Fin (d + 1) := ⟨1, by omega⟩; let q2 : Fin (d + 1) := ⟨2, by omega⟩
          exact mkD ((hq_part 1 (by omega)).2 rfl) ((hq_part 2 (by omega)).1 rfl)
            (hP_disj _ _) (hP_disj _ _) (hP_disj _ _)
            (fun h ↦ absurd (congrArg Fin.val (hq_inj (hT.1 (hq0 ▸ h)))) (by dsimp [q2]; omega))
            (hP_no_cross ⟨i.val - 2, by omega⟩ (qT q2) (by dsimp; omega)
              (hq_ne q2 (Nat.le_succ 1)))
            (hP_no_cross ⟨i.val - 1, by omega⟩ (qT q1) (by dsimp; omega) (hq_ne q1 le_rfl))
            (by simpa [x1, q2, show i = ⟨L - 1, by omega⟩ from Fin.ext (by dsimp; omega),
              show (⟨2, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ from
                Fin.ext hd2.symm] using hPL_qd)
            (hq0 ▸ (hq_step ⟨0, Nat.zero_lt_succ d⟩ (by dsimp; omega)).symm)
            (hq_step q1 (by dsimp [q1]; omega))
  have hconn : G.Adj (φ (tadpoleEnd s)) (P ⟨L - 1, by omega⟩) ∨
      ∃ u : V, G.Adj (φ (tadpoleEnd s)) u ∧ G.Adj (P ⟨L - 1, by omega⟩) u ∧
        ∀ v : TadpoleVert s, v ≠ tadpoleEnd s → ¬ G.Adj u (φ v) := by
    rcases Nat.mod_two_eq_zero_or_one (L - 1) with h0 | h1
    · exact .inl (hall_pos ⟨L - 1, by omega⟩ h0).adj
    · have hlt2 : L - 2 + 1 < L := by omega
      have hst : G.Adj (P ⟨L - 1, by omega⟩) (P ⟨L - 2, by omega⟩) :=
        (show (⟨L - 2 + 1, hlt2⟩ : Fin L) = ⟨L - 1, by omega⟩ from Fin.ext (by dsimp; omega)) ▸
          (hP_step ⟨L - 2, by omega⟩ hlt2).symm
      exact .inr ⟨P ⟨L - 2, by omega⟩, (hall_pos ⟨L - 2, by omega⟩ (by dsimp; omega)).adj, hst,
        fun v hv ↦ hP_no_cross ⟨L - 2, by omega⟩ v (by dsimp; omega) hv⟩
  refine ⟨hall_pos, fun w hopp ↦ ?_⟩
  have hext := tadpole_extension_of_adj_head hF hAB huniv hT
    (fun ⟨v, hv⟩ ↦ hP_disj ⟨L - 1, by omega⟩ v hv.symm) hconn ⟨h₀, hh₀, hh₀_adj⟩ hopp
  refine ⟨hext.1, fun hnw ↦ ?_⟩
  by_cases hwe : w = tadpoleEnd s
  · subst hwe; rcases Nat.mod_two_eq_zero_or_one (L - 1) with h0 | h1
    · exact (hall_pos ⟨L - 1, by omega⟩ h0).symm
    · exact absurd ((hP_part (L - 1) (by omega)).2 h1) (by
        rcases hopp with ⟨hA, _⟩ | ⟨_, hA⟩
        exacts [Set.disjoint_left.mp hAB.disjoint hA,
          fun _ ↦ Set.disjoint_left.mp hAB.disjoint hA hxB])
  · exact hext.2 hwe hnw

end ChordlessBridge

end Papers.arxiv_2512_14886

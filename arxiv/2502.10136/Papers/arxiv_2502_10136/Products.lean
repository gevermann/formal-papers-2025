module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Dravec, Vesna Iršič Chenoweth, Andrej
   Taranenko, "The radius capture number", arXiv:2502.10136, https://arxiv.org/abs/2502.10136.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10136.ProductsCartesian
public import Papers.arxiv_2502_10136.Bounds

import PaperLib.Combinatorics.FailedZeroForcing.Products

/-!
# Radius Capture Number of Graph Products

Formalizes Section 5.4 (*Graph products*, `main.tex`, lines
516–623) of Tanja Dravec, Vesna Iršič Chenoweth, and Andrej Taranenko, *The radius capture
number* (`arXiv:2502.10136`), under standard Lean axioms.

Product inclusions, layer isomorphisms, weak retracts, Lemma `\label{l:farEnough}` (erratum and
repairs), Theorem `\label{thm:Cartesian}` (erratum and repairs), and Hamming graphs `H(d, q)`
(erratum and repaired corollary) are formalized in `Papers.arxiv_2502_10136.ProductsCartesian`
and publicly re-exported here. This module completes Section 5.4 with the strong product theorem,
the lexicographic product theorem, and concrete witnesses.

## Main declarations

* Strong product (`main.tex:580-588`): `radiusCaptureNumber_strongProd`.
* Lexicographic product (`main.tex:602-622`): `radiusCaptureNumber_lexProd`.
* Concrete witnesses: `radiusCaptureNumber_cycleGraph_four_boxProd`,
  `radiusCaptureNumber_top_fin_two_boxProd_cycleGraph_four`,
  `radiusCaptureNumber_uniformHammingGraph_three_three`,
  `radiusCaptureNumber_top_fin_two_strongProd_cycleGraph_four`,
  `radiusCaptureNumber_strongProd_top_fin_one_cycleGraph_four`,
  `radiusCaptureNumber_cycleGraph_four_lexProd_top_fin_two`,
  `radiusCaptureNumber_top_fin_two_lexProd_cycleGraph_four`,
  `radiusCaptureNumber_top_fin_two_lexProd_cycleGraph_six`,
  `radiusCaptureNumber_cycleGraph_six_lexProd_top_fin_two`,
  `radiusCaptureNumber_top_fin_two_lexProd_top_fin_two`.

## Formalization Notes

See `Papers.arxiv_2502_10136.ProductsCartesian` for the three source discrepancies in Section 5.4
(`l:farEnough` on `K₁`, `thm:Cartesian` (ii) on `K₁ □ K₂`, and Hamming corollary on `H(2, 1)`).
No additional errata occur in the strong or lexicographic product theorems.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2502_10136

/-! ### 1. Strong Product Theorem (`main.tex:580-588`) -/

section StrongProduct

variable {V W : Type*}

private lemma exists_isStepOrStay_edist_le {G : SimpleGraph V} (hG : G.Connected) {m : ℕ}
    {g u : V} (hgu : G.edist g u ≤ (m + 1 : ℕ)) :
    ∃ g' : V, G.IsStepOrStay g g' ∧ G.edist g' u ≤ (m : ℕ∞) := by
  have hdist : G.dist g u ≤ m + 1 := by
    rw [← (hG g u).coe_dist_eq_edist, Nat.cast_le] at hgu; exact hgu
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist g u
  cases p with
  | nil => exact ⟨g, G.isStepOrStay_refl g, by simp⟩
  | @cons _ g' _ hadj q =>
    have hq : q.length ≤ m := by rw [Walk.length_cons] at hp; omega
    exact ⟨g', IsStepOrStay.of_adj hadj, (SimpleGraph.edist_le q).trans (Nat.cast_le.mpr hq)⟩

private lemma strongProd_phase2 {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    {m : ℕ} {h v : W} (hcap : CopTurnRadiusCaptures H m h v) :
    ∀ {g u : V}, G.edist g u ≤ (m + 1 : ℕ) → CopTurnRadiusCaptures (G ⊠ H) m (g, h) (u, v) := by
  induction hcap with
  | @caught h v hd =>
    intro g u hgu; obtain ⟨g', hg', hg'u⟩ := exists_isStepOrStay_edist_le hG hgu
    refine .copWin ((isStepOrStay_strongProd_iff (x := (g, h)) (y := (g', h))).mpr
      ⟨hg', H.isStepOrStay_refl h⟩) ?_
    rw [PaperLib.SimpleGraph.edist_strongProd]; exact max_le hg'u hd
  | @copWin h v h' hh' hd =>
    intro g u hgu; obtain ⟨g', hg', hg'u⟩ := exists_isStepOrStay_edist_le hG hgu
    refine .copWin
      ((isStepOrStay_strongProd_iff (x := (g, h)) (y := (g', h'))).mpr ⟨hg', hh'⟩) ?_
    rw [PaperLib.SimpleGraph.edist_strongProd]; exact max_le hg'u hd
  | @step h v h' hh' _ ih =>
    intro g u hgu; obtain ⟨g', hg', hg'u⟩ := exists_isStepOrStay_edist_le hG hgu
    refine .step ((isStepOrStay_strongProd_iff (x := (g, h)) (y := (g', h'))).mpr ⟨hg', hh'⟩)
      fun ⟨u', v'⟩ hrob ↦ ?_
    obtain ⟨hu', hv'⟩ := isStepOrStay_strongProd_iff.mp hrob
    have hgu' : G.edist g' u' ≤ (m + 1 : ℕ) := by
      have htri := G.edist_triangle.trans (add_le_add hg'u (edist_le_one_of_isStepOrStay hu'))
      simpa [Nat.cast_add] using htri
    exact ih v' hv' hgu'

/-- **Strong product theorem (`main.tex:580-588`)**: for connected graphs `G` and `H`,
`rc(G ⊠ H) = max (rc G) (rc H)`. -/
theorem radiusCaptureNumber_strongProd {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) :
    radiusCaptureNumber (G ⊠ H) = max (radiusCaptureNumber G) (radiusCaptureNumber H) := by
  have : Nonempty V := hG.nonempty; have : Nonempty W := hH.nonempty
  refine le_antisymm ?_
    (max_le (isWeakRetractOf_strongProd_left G H).radiusCaptureNumber_le
      (isWeakRetractOf_strongProd_right G H).radiusCaptureNumber_le)
  by_cases hGtop : radiusCaptureNumber G = ⊤
  · simp [hGtop]
  · by_cases hHtop : radiusCaptureNumber H = ⊤
    · simp [hHtop]
    · set k : ℕ := (radiusCaptureNumber G).toNat; set ℓ : ℕ := (radiusCaptureNumber H).toNat
      set m : ℕ := max k ℓ
      have hk : (k : ℕ∞) = radiusCaptureNumber G := ENat.natCast_toNat hGtop
      have hℓ : (ℓ : ℕ∞) = radiusCaptureNumber H := ENat.natCast_toNat hHtop
      rw [← hk, ← hℓ, ← Nat.mono_cast.map_max, radiusCaptureNumber_le_iff]
      obtain ⟨g₁, hg₁⟩ := (isRadiusCaptureWin_toNat hGtop).mono (le_max_left k ℓ)
      obtain ⟨h₁, hh₁⟩ := (isRadiusCaptureWin_toNat hHtop).mono (le_max_right k ℓ)
      refine ⟨(g₁, h₁), fun ⟨u₁, v₁⟩ ↦ ?_⟩
      suffices ∀ g u : V, CopTurnRadiusCaptures G m g u →
          ∀ v : W, CopTurnRadiusCaptures (G ⊠ H) m (g, h₁) (u, v) from
        this g₁ u₁ (hg₁ u₁) v₁
      intro g u hcap
      induction hcap with
      | @caught g u hd =>
        intro v
        exact strongProd_phase2 hG (hh₁ v)
          (hd.trans (by simp only [Nat.cast_add, Nat.cast_one]; exact le_self_add))
      | @copWin g u g' hg' hd =>
        intro v
        have hgu : G.edist g u ≤ (m + 1 : ℕ) := by
          have htri := G.edist_triangle.trans (add_le_add (edist_le_one_of_isStepOrStay hg') hd)
          simpa [Nat.cast_add, add_comm] using htri
        exact strongProd_phase2 hG (hh₁ v) hgu
      | @step g u g' hg' _ ih =>
        intro v
        refine .step ((isStepOrStay_strongProd_iff (x := (g, h₁)) (y := (g', h₁))).mpr
          ⟨hg', H.isStepOrStay_refl h₁⟩) fun ⟨u', _⟩ hrob ↦ ?_
        exact ih u' (isStepOrStay_fst_of_strongProd hrob) _

end StrongProduct

/-! ### 2. Lexicographic Product Theorem (`main.tex:602-622`) -/

section LexicographicProduct

variable {V W : Type*}

private lemma isStepOrStay_snd_of_lexProd_same_fst {G : SimpleGraph V} {H : SimpleGraph W}
    {g : V} {h h' : W} (step : (G.lexProd H).IsStepOrStay (g, h) (g, h')) :
    H.IsStepOrStay h h' := by
  rcases step with e | a
  · exact (Prod.mk.inj e).2 ▸ H.isStepOrStay_refl h
  · exact IsStepOrStay.of_adj ((lexProd_adj.mp a).resolve_left (G.loopless.irrefl g)).2

private lemma adj_fst_of_lexProd_isStepOrStay_ne {G : SimpleGraph V} {H : SimpleGraph W}
    {g g' : V} {h h' : W} (hne : g ≠ g') (step : (G.lexProd H).IsStepOrStay (g, h) (g', h')) :
    G.Adj g g' := by
  rcases step with e | a
  · exact absurd (congrArg Prod.fst e) hne
  · exact (lexProd_adj.mp a).resolve_right fun ⟨heq, _⟩ ↦ hne heq

private lemma isRadiusCaptureWin_lexProd_of_ge_one [Nontrivial V] [Nonempty W]
    {G : SimpleGraph V} (hG : G.Connected) (H : SimpleGraph W) {k : ℕ} (hk : 1 ≤ k)
    (hwin : IsRadiusCaptureWin G k) : IsRadiusCaptureWin (G.lexProd H) k := by
  obtain ⟨h₀⟩ := ‹Nonempty W›; obtain ⟨g₁, hg₁⟩ := hwin
  refine ⟨(g₁, h₀), fun ⟨u₁, v₁⟩ ↦ ?_⟩
  suffices ∀ g u : V, CopTurnRadiusCaptures G k g u →
      ∀ h v : W, CopTurnRadiusCaptures (G.lexProd H) k (g, h) (u, v) from
    this g₁ u₁ (hg₁ u₁) h₀ v₁
  have hsame : ∀ (g : V) (h v : W), CopTurnRadiusCaptures (G.lexProd H) k (g, h) (g, v) := by
    intro g h v; obtain ⟨g', hg'⟩ := exists_adj_of_nontrivial_connected hG g
    have hadj : (G.lexProd H).Adj (g, h) (g', h) := lexProd_adj.mpr (Or.inl hg')
    refine .copWin (IsStepOrStay.of_adj hadj) ?_
    rw [edist_lexProd_of_ne_fst hg'.ne.symm, edist_eq_one_iff_adj.mpr hg'.symm]
    exact Nat.cast_le.mpr hk
  intro g u hcap
  induction hcap with
  | @caught g u hd =>
    intro h v
    by_cases hgu : g = u
    · subst hgu; exact hsame g h v
    · refine .caught ?_; rwa [edist_lexProd_of_ne_fst hgu]
  | @copWin g u g' hg' hd =>
    intro h v
    by_cases hgu : g = u
    · subst hgu; exact hsame g h v
    · by_cases hg'u : g' = u
      · subst hg'u
        have hadj : (G.lexProd H).Adj (g, h) (g', v) :=
          lexProd_adj.mpr (Or.inl (hg'.resolve_left hgu))
        exact .copWin (IsStepOrStay.of_adj hadj) (by simp)
      · refine .copWin (isStepOrStay_lexProd_left h hg') ?_
        rwa [edist_lexProd_of_ne_fst hg'u]
  | @step g u g' hg' _ ih =>
    intro h v
    refine .step (isStepOrStay_lexProd_left h hg') fun ⟨u', v'⟩ hrob ↦ ?_
    exact ih u' (isStepOrStay_fst_of_lexProd hrob) h v'

private lemma lexProd_zero_phase2 {G : SimpleGraph V} {H : SimpleGraph W}
    {u : V} {h v : W} (hcap : CopTurnRadiusCaptures H 0 h v) :
    CopTurnRadiusCaptures (G.lexProd H) 0 (u, h) (u, v) := by
  induction hcap with
  | @caught h v hd =>
    obtain rfl : h = v := SimpleGraph.edist_eq_zero_iff.mp (le_antisymm hd bot_le)
    exact .caught (by simp)
  | @copWin h v h' hh' hd =>
    obtain rfl : h' = v := SimpleGraph.edist_eq_zero_iff.mp (le_antisymm hd bot_le)
    exact .copWin (isStepOrStay_lexProd_right u hh') (by simp)
  | @step h v h' hh' _ ih =>
    refine .step (isStepOrStay_lexProd_right u hh') fun ⟨u', v'⟩ hrob ↦ ?_
    by_cases hu' : u = u'
    · subst hu'; exact ih v' (isStepOrStay_snd_of_lexProd_same_fst hrob)
    · have hadj : (G.lexProd H).Adj (u, h') (u', v') :=
        lexProd_adj.mpr (Or.inl (adj_fst_of_lexProd_isStepOrStay_ne hu' hrob))
      exact .copWin (IsStepOrStay.of_adj hadj) (by simp)

private lemma isRadiusCaptureWin_lexProd_zero {G : SimpleGraph V} {H : SimpleGraph W}
    (hG0 : IsRadiusCaptureWin G 0) (hH0 : IsRadiusCaptureWin H 0) :
    IsRadiusCaptureWin (G.lexProd H) 0 := by
  obtain ⟨g₁, hg₁⟩ := hG0; obtain ⟨h₁, hh₁⟩ := hH0
  refine ⟨(g₁, h₁), fun ⟨u₁, v₁⟩ ↦ ?_⟩
  suffices ∀ g u : V, CopTurnRadiusCaptures G 0 g u →
      ∀ v : W, CopTurnRadiusCaptures (G.lexProd H) 0 (g, h₁) (u, v) from
    this g₁ u₁ (hg₁ u₁) v₁
  intro g u hcap
  induction hcap with
  | @caught g u hd =>
    intro v
    obtain rfl : g = u := SimpleGraph.edist_eq_zero_iff.mp (le_antisymm hd bot_le)
    exact lexProd_zero_phase2 (hh₁ v)
  | @copWin g u g' hg' hd =>
    intro v
    obtain rfl : g' = u := SimpleGraph.edist_eq_zero_iff.mp (le_antisymm hd bot_le)
    by_cases hgu : g = g'
    · subst hgu; exact lexProd_zero_phase2 (hh₁ v)
    · have hadj : (G.lexProd H).Adj (g, h₁) (g', v) :=
        lexProd_adj.mpr (Or.inl (hg'.resolve_left hgu))
      exact .copWin (IsStepOrStay.of_adj hadj) (by simp)
  | @step g u g' hg' _ ih =>
    intro v
    refine .step (isStepOrStay_lexProd_left h₁ hg') fun ⟨u', v'⟩ hrob ↦ ?_
    exact ih u' (isStepOrStay_fst_of_lexProd hrob) v'

private lemma not_isRadiusCaptureWin_lexProd_zero_of_one_le {G : SimpleGraph V}
    {H : SimpleGraph W} (hH : ¬ IsRadiusCaptureWin H 0) :
    ¬ IsRadiusCaptureWin (G.lexProd H) 0 := by
  let I : V × W → V × W → Prop :=
    fun p q ↦ p.1 = q.1 ∧ ¬ CopTurnRadiusCaptures H 0 p.2 q.2
  refine not_isRadiusCaptureWin_of_invariant I ?_ ?_ ?_
  · rintro ⟨g₁, h₁⟩
    have hex : ∃ v₁ : W, ¬ CopTurnRadiusCaptures H 0 h₁ v₁ := by
      by_contra hall; push Not at hall; exact hH ⟨h₁, hall⟩
    obtain ⟨v₁, hv₁⟩ := hex; exact ⟨(g₁, v₁), rfl, hv₁⟩
  · rintro ⟨g, h⟩ ⟨u, v⟩ ⟨_, hnot⟩ hd
    obtain ⟨_, rfl⟩ := Prod.mk.inj (SimpleGraph.edist_eq_zero_iff.mp (le_antisymm hd bot_le))
    exact hnot (.caught (by simp))
  · rintro ⟨g, h⟩ ⟨u, v⟩ ⟨g', h'⟩ ⟨hgu, hnot⟩ hstep
    dsimp only at hgu; subst hgu
    refine ⟨fun hd ↦ ?_, ?_⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SimpleGraph.edist_eq_zero_iff.mp (le_antisymm hd bot_le))
      exact hnot (.copWin (isStepOrStay_snd_of_lexProd_same_fst hstep) (by simp))
    · by_cases hgg' : g = g'
      · subst hgg'
        have hHh := isStepOrStay_snd_of_lexProd_same_fst hstep
        have hex : ∃ v' : W, H.IsStepOrStay v v' ∧ ¬ CopTurnRadiusCaptures H 0 h' v' := by
          by_contra hall; push Not at hall; exact hnot (.step hHh hall)
        obtain ⟨v', hv', hv'not⟩ := hex
        exact ⟨(g, v'), isStepOrStay_lexProd_right g hv', rfl, hv'not⟩
      · have hadj := adj_fst_of_lexProd_isStepOrStay_ne hgg' hstep
        have hex : ∃ v' : W, ¬ CopTurnRadiusCaptures H 0 h' v' := by
          by_contra hall; push Not at hall; exact hH ⟨h', hall⟩
        obtain ⟨v', hv'not⟩ := hex
        exact ⟨(g', v'), IsStepOrStay.of_adj (lexProd_adj.mpr (Or.inl hadj)), rfl, hv'not⟩

/-- **Lexicographic product theorem (`main.tex:602-622`)**: for any nontrivial connected graph `G`
and connected graph `H`, `rc(G.lexProd H) = if 1 ≤ rc G then rc G else min 1 (rc H)`. -/
theorem radiusCaptureNumber_lexProd [Nontrivial V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) :
    radiusCaptureNumber (G.lexProd H) =
      if 1 ≤ radiusCaptureNumber G then radiusCaptureNumber G
      else min 1 (radiusCaptureNumber H) := by
  have : Nonempty V := hG.nonempty; have : Nonempty W := hH.nonempty
  split_ifs with hge1
  · by_cases hGtop : radiusCaptureNumber G = ⊤
    · rw [hGtop, eq_top_iff]
      exact hGtop ▸ (isWeakRetractOf_lexProd_left G H).radiusCaptureNumber_le
    · set k : ℕ := (radiusCaptureNumber G).toNat
      have hk : (k : ℕ∞) = radiusCaptureNumber G := ENat.natCast_toNat hGtop
      have hk1 : 1 ≤ k := by rw [← hk, ← Nat.cast_one, Nat.cast_le] at hge1; exact hge1
      refine le_antisymm ?_ (isWeakRetractOf_lexProd_left G H).radiusCaptureNumber_le
      rw [← hk, radiusCaptureNumber_le_iff]
      exact isRadiusCaptureWin_lexProd_of_ge_one hG H hk1 (isRadiusCaptureWin_toNat hGtop)
  · have hG0 : radiusCaptureNumber G = 0 := by rw [not_le, Order.lt_one_iff] at hge1; exact hge1
    have hwinG0 : IsRadiusCaptureWin G 0 := by
      rw [← radiusCaptureNumber_le_iff, hG0]; exact zero_le
    by_cases hH0 : radiusCaptureNumber H = 0
    · rw [hH0, min_eq_right (zero_le : (0 : ℕ∞) ≤ 1), ← nonpos_iff_eq_zero, ← Nat.cast_zero,
        radiusCaptureNumber_le_iff]
      exact isRadiusCaptureWin_lexProd_zero hwinG0
        (by rw [← radiusCaptureNumber_le_iff, hH0]; exact zero_le)
    · have h1H : 1 ≤ radiusCaptureNumber H := Order.one_le_iff_ne_zero.mpr hH0
      rw [min_eq_left h1H]
      refine le_antisymm ?_ ?_
      · rw [← Nat.cast_one, radiusCaptureNumber_le_iff]
        exact isRadiusCaptureWin_lexProd_of_ge_one hG H le_rfl (hwinG0.mono (Nat.zero_le 1))
      · rw [← Nat.cast_one]
        refine succ_le_radiusCaptureNumber_iff.mpr
          (not_isRadiusCaptureWin_lexProd_zero_of_one_le ?_)
        rw [← lt_radiusCaptureNumber_iff, Nat.cast_zero]; exact pos_iff_ne_zero.mpr hH0

end LexicographicProduct

/-! ### 3. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma connected_cycleGraph_four : (cycleGraph 4).Connected :=
  SimpleGraph.connected_cycleGraph_add_one (n := 3)

private lemma connected_cycleGraph_six : (cycleGraph 6).Connected :=
  SimpleGraph.connected_cycleGraph_add_one (n := 5)

/-- Positive and negative witness for `C₄ □ C₄`: `rc(C₄ □ C₄) = 3` and `C₄ □ C₄ ∉ CWRC(2)`. -/
theorem radiusCaptureNumber_cycleGraph_four_boxProd :
    radiusCaptureNumber (cycleGraph 4 □ cycleGraph 4) = 3 ∧
      ¬ IsRadiusCaptureWin (cycleGraph 4 □ cycleGraph 4) 2 := by
  have heq :
      radiusCaptureNumber (cycleGraph 4) = (cycleGraph 4).radius - 1 :=
    radiusCaptureNumber_cycleGraph_eq_radius_sub_one (by decide)
  have hrc4 : radiusCaptureNumber (cycleGraph 4) = 1 := by
    simpa using radiusCaptureNumber_cycleGraph (n := 4) (by decide)
  have hval : radiusCaptureNumber (cycleGraph 4 □ cycleGraph 4) = 3 := by
    rw [radiusCaptureNumber_boxProd_eq_of_eq_radius_sub_one
      connected_cycleGraph_four connected_cycleGraph_four heq, hrc4]
    norm_num
  refine ⟨hval, ?_⟩
  rw [← lt_radiusCaptureNumber_iff, hval]
  norm_num

/-- Separation witness `rc(K₂ □ C₄) = 2` (contrasting with `rc(K₂ ⊠ C₄) = 1`). -/
theorem radiusCaptureNumber_top_fin_two_boxProd_cycleGraph_four :
    radiusCaptureNumber ((⊤ : SimpleGraph (Fin 2)) □ cycleGraph 4) = 2 := by
  have heq : radiusCaptureNumber (⊤ : SimpleGraph (Fin 2)) =
      (⊤ : SimpleGraph (Fin 2)).radius - 1 := by
    rw [radiusCaptureNumber_top, radius_top]; simp
  have hrc4 : radiusCaptureNumber (cycleGraph 4) = 1 := by
    simpa using radiusCaptureNumber_cycleGraph (n := 4) (by decide)
  rw [radiusCaptureNumber_boxProd_eq_of_eq_radius_sub_one connected_top
    connected_cycleGraph_four heq, radiusCaptureNumber_top, hrc4]
  norm_num

/-- Concrete Hamming graph witness: `rc(H(3, 3)) = 2`. -/
theorem radiusCaptureNumber_uniformHammingGraph_three_three :
    radiusCaptureNumber (uniformHammingGraph 3 3) = 2 := by
  simpa using
    radiusCaptureNumber_uniformHammingGraph (d := 3) (q := 3) (Or.inl ⟨by decide, by decide⟩)

/-- Strong product witness on nontrivial factors: `rc(K₂ ⊠ C₄) = 1`. -/
theorem radiusCaptureNumber_top_fin_two_strongProd_cycleGraph_four :
    radiusCaptureNumber ((⊤ : SimpleGraph (Fin 2)) ⊠ cycleGraph 4) = 1 := by
  have hrc4 : radiusCaptureNumber (cycleGraph 4) = 1 := by
    simpa using radiusCaptureNumber_cycleGraph (n := 4) (by decide)
  rw [radiusCaptureNumber_strongProd connected_top connected_cycleGraph_four,
    radiusCaptureNumber_top, hrc4]
  simp

/-- Strong product witness with a `K₁` factor: `rc(K₁ ⊠ C₄) = 1`, showing `Nontrivial` is not
needed for the strong product theorem. -/
theorem radiusCaptureNumber_strongProd_top_fin_one_cycleGraph_four :
    radiusCaptureNumber ((⊤ : SimpleGraph (Fin 1)) ⊠ cycleGraph 4) = 1 := by
  have hrc4 : radiusCaptureNumber (cycleGraph 4) = 1 := by
    simpa using radiusCaptureNumber_cycleGraph (n := 4) (by decide)
  rw [radiusCaptureNumber_strongProd connected_top connected_cycleGraph_four,
    radiusCaptureNumber_top, hrc4]
  simp

/-- Lexicographic product witness (`1 ≤ rc G` branch): `rc(C₄ ∘ K₂) = 1`. -/
theorem radiusCaptureNumber_cycleGraph_four_lexProd_top_fin_two :
    radiusCaptureNumber ((cycleGraph 4).lexProd (⊤ : SimpleGraph (Fin 2))) = 1 := by
  have hrc4 : radiusCaptureNumber (cycleGraph 4) = 1 := by
    simpa using radiusCaptureNumber_cycleGraph (n := 4) (by decide)
  rw [radiusCaptureNumber_lexProd connected_cycleGraph_four connected_top, hrc4]
  simp

/-- Lexicographic product witness (`rc G = 0, 1 ≤ rc H` branch): `rc(K₂ ∘ C₄) = 1`. -/
theorem radiusCaptureNumber_top_fin_two_lexProd_cycleGraph_four :
    radiusCaptureNumber ((⊤ : SimpleGraph (Fin 2)).lexProd (cycleGraph 4)) = 1 := by
  have hrc4 : radiusCaptureNumber (cycleGraph 4) = 1 := by
    simpa using radiusCaptureNumber_cycleGraph (n := 4) (by decide)
  rw [radiusCaptureNumber_lexProd connected_top connected_cycleGraph_four,
    radiusCaptureNumber_top, hrc4]
  simp

/-- Lexicographic product witness showing `min 1 (rc H) < rc H`: `rc(K₂ ∘ C₆) = 1 < 2 = rc(C₆)`.
-/
theorem radiusCaptureNumber_top_fin_two_lexProd_cycleGraph_six :
    radiusCaptureNumber ((⊤ : SimpleGraph (Fin 2)).lexProd (cycleGraph 6)) = 1 ∧
      radiusCaptureNumber ((⊤ : SimpleGraph (Fin 2)).lexProd (cycleGraph 6)) <
        radiusCaptureNumber (cycleGraph 6) := by
  have hrc6 : radiusCaptureNumber (cycleGraph 6) = 2 := by
    simpa using radiusCaptureNumber_cycleGraph (n := 6) (by decide)
  have hval : radiusCaptureNumber ((⊤ : SimpleGraph (Fin 2)).lexProd (cycleGraph 6)) = 1 := by
    rw [radiusCaptureNumber_lexProd connected_top connected_cycleGraph_six,
      radiusCaptureNumber_top, hrc6]
    simp
  refine ⟨hval, ?_⟩
  rw [hval, hrc6]
  norm_num

/-- Lexicographic product witness (`1 < rc G` branch): `rc(C₆ ∘ K₂) = 2`. -/
theorem radiusCaptureNumber_cycleGraph_six_lexProd_top_fin_two :
    radiusCaptureNumber ((cycleGraph 6).lexProd (⊤ : SimpleGraph (Fin 2))) = 2 := by
  have hrc6 : radiusCaptureNumber (cycleGraph 6) = 2 := by
    simpa using radiusCaptureNumber_cycleGraph (n := 6) (by decide)
  rw [radiusCaptureNumber_lexProd connected_cycleGraph_six connected_top, hrc6]
  simp

/-- Lexicographic product witness (`rc G = 0, rc H = 0` branch): `rc(K₂ ∘ K₂) = 0`. -/
theorem radiusCaptureNumber_top_fin_two_lexProd_top_fin_two :
    radiusCaptureNumber ((⊤ : SimpleGraph (Fin 2)).lexProd (⊤ : SimpleGraph (Fin 2))) = 0 := by
  rw [radiusCaptureNumber_lexProd connected_top connected_top, radiusCaptureNumber_top]
  simp

end Witnesses

end Papers.arxiv_2502_10136

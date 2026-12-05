module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Nils van de Berg, Robin
   Simoens, "Counting cospectral graphs obtained via switching", arXiv:2503.08627,
   https://arxiv.org/abs/2503.08627, DOI: https://doi.org/10.1016/j.disc.2025.114775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08627.Defs

/-!
# Section 3 Asymptotic Counting: Cardinality of `calT` and `calS`, Upper Bound, and Unique Extension

This module formalizes the first half of Section 3 (`sec:thmproof`) of Abiad, van de Berg, and
Simoens, *Counting cospectral graphs obtained via switching* (`arXiv:2503.08627`):

1. **Block-graph and index-splitting utilities**: `firstRestEquiv`, `permFirst`,
   `mkBlockGraph_hasQGammaSwitchingTuple`, `outsideVec_mem_calT`, and
   `exists_iso_calT_of_hasQGammaSwitchingTuple`.
2. **Lemma 10 (`lem:sizeS`)**: exact cardinality of $\mathcal{T}_n(Q,\Gamma)$ (`card_calT`) and
   asymptotic cardinality of $\mathcal{S}_n(Q,\Gamma)$ (`isEquivalent_card_calS`).
3. **Lemma 11 (`lem:upperbound`) and Remark (line 520)**: orbit lower bound via
   $\mathrm{Aut}_Q(\Gamma)$ acting on $\mathcal{S}_n(Q,\Gamma)$ and asymptotic upper bounds on
   `qGammaMateCount` with distinguishing (`qGammaMateCount_upperBound`) and without
   distinguishing (`qGammaMateCount_upperBound_without_distinguishing`).
4. **Lemma 12 (`lem:uniqueext`)**: unique extension of a $(Q,\Gamma)$-switching tuple after
   deleting one vertex from the tuple (`eq_of_hasQGammaSwitchingTuple_eq_outside`).

## Main declarations

- `Papers.«arxiv-2503.08627».card_calT`, `Papers.«arxiv-2503.08627».isEquivalent_card_calS`
- `Papers.«arxiv-2503.08627».qGammaMateCount_upperBound`,
  `Papers.«arxiv-2503.08627».qGammaMateCount_upperBound_without_distinguishing`
- `Papers.«arxiv-2503.08627».eq_of_hasQGammaSwitchingTuple_eq_outside`
- `Papers.«arxiv-2503.08627».firstRestEquiv`, `Papers.«arxiv-2503.08627».permFirst`,
  `Papers.«arxiv-2503.08627».exists_iso_calT_of_hasQGammaSwitchingTuple`

## Source correspondence

Corresponds to `paper_enumeration.tex` (`arXiv:2503.08627`),
Section 3 (`sec:thmproof`, lines 433–533): `\label{lem:sizeS}`, `\label{lem:upperbound}`
and the remark following it (line 520), and `\label{lem:uniqueext}`.
-/

public section

namespace Papers.arxiv_2503_08627

open Filter Asymptotics
open scoped Topology Finset Matrix

/-! ### 0. Block-Graph Helpers and Asymptotic Utilities -/

/-- Decidability irrelevance for `SimpleGraph.HasQGammaSwitchingTuple`. -/
theorem hasQGammaSwitchingTuple_congr_decidable {V W : Type*} [Fintype V]
    (G : SimpleGraph W) (Q : Matrix V V ℝ) (Γ : SimpleGraph V) (X : V ↪ W)
    (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.HasQGammaSwitchingTuple V W _ G d₁ Q Γ X ↔
      @SimpleGraph.HasQGammaSwitchingTuple V W _ G d₂ Q Γ X := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- Decidability irrelevance for `SimpleGraph.qSwitch`. -/
theorem qSwitch_congr_decidable {V W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (Q : Matrix V V ℝ) (X : V ↪ W) (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.qSwitch V W _ _ G d₁ Q X = @SimpleGraph.qSwitch V W _ _ G d₂ Q X := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- `firstEmb h` is a `(Q, Γ)`-switching tuple of `mkBlockGraph h Γ V C` whenever
`Γ ∈ switchingGraphs Q` and every outside column lies in `Q.respectingVecs`. -/
theorem mkBlockGraph_hasQGammaSwitchingTuple {m n : ℕ} (h : m ≤ n)
    {Q : Matrix (Fin m) (Fin m) ℝ} {Γ : SimpleGraph (Fin m)} (hΓ : Γ ∈ switchingGraphs Q)
    {V : Fin (n - m) → Fin m → ℝ} (hV : ∀ y, V y ∈ Q.respectingVecs)
    (C : SimpleGraph (Fin (n - m))) :
    @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _
      (mkBlockGraph h Γ V C) (Classical.decRel _) Q Γ (firstEmb h) := by
  classical
  refine ⟨mkBlockGraph_comap_firstEmb h Γ V C, ?_, fun w hw ↦ ?_⟩
  · have hadj : ((mkBlockGraph h Γ V C).comap (firstEmb h)).adjMatrix ℝ = Γ.adjMatrix ℝ := by
      ext i j; simp [SimpleGraph.adjMatrix_apply, mkBlockGraph_comap_firstEmb]
    rw [Matrix.isSwitchingGraph_iff, Matrix.switchedAdjMatrix_def, hadj,
      ← Matrix.switchedAdjMatrix_def, ← Matrix.isSwitchingGraph_iff]
    exact (mem_switchingGraphs_iff Q Γ).mp hΓ
  · rw [← Set.mem_compl_iff, ← range_restEmb_eq_compl h] at hw
    obtain ⟨y, rfl⟩ := hw
    have hvec : (fun i ↦ if (mkBlockGraph h Γ V C).Adj (firstEmb h i) (restEmb h y) then
        (1 : ℝ) else 0) = V y := by
      ext i
      rw [mkBlockGraph_adj_first_rest]
      rcases (hV y).1 i with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hvec]
    exact hV y

/-- Outside connection vectors of a graph with `(Q, Γ)`-switching tuple `firstEmb h` lie in
`Q.respectingVecs`. -/
theorem outsideVec_mem_respectingVecs {m n : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {Γ : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)} (h : m ≤ n)
    (hGX : @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ G
      (Classical.decRel G.Adj) Q Γ (firstEmb h))
    (y : Fin (n - m)) : outsideVec h G y ∈ Q.respectingVecs := by
  classical
  have hy : restEmb h y ∉ Set.range (firstEmb h) :=
    Set.disjoint_right.mp (disjoint_range_firstEmb_restEmb h) ⟨y, rfl⟩
  have hvec : outsideVec h G y = fun i ↦ if G.Adj (firstEmb h i) (restEmb h y) then 1 else 0 := by
    ext i; exact outsideVec_apply h G y i
  rw [hvec]
  exact hGX.2.2 (restEmb h y) hy

/-- Outside connection vectors of any graph in `calT Q Γ n` lie in `Q.respectingVecs`. -/
theorem outsideVec_mem_calT {m n : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {Γ : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)} (h : m ≤ n)
    (hG : G ∈ calT Q Γ n) (y : Fin (n - m)) : outsideVec h G y ∈ Q.respectingVecs := by
  classical
  rw [mem_calT_iff] at hG
  obtain ⟨h', hGX, _⟩ := hG
  exact outsideVec_mem_respectingVecs h hGX y

/-- The set `Q.respectingVecs` has positive cardinality (since `0 ∈ Q.respectingVecs`). -/
theorem card_respectingVecs_pos {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) :
    0 < Nat.card Q.respectingVecs := by
  have : Nonempty Q.respectingVecs := ⟨⟨0, Matrix.zero_mem_respectingVecs Q⟩⟩
  exact Nat.card_pos

/-- Canonical splitting equivalence `Fin m ⊕ Fin (n - m) ≃ Fin n` along `firstEmb h` and
`restEmb h`. -/
def firstRestEquiv {m n : ℕ} (h : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n where
  toFun := Sum.elim (firstEmb h) (restEmb h)
  invFun v := if hv : v.1 < m then Sum.inl ⟨v.1, hv⟩ else Sum.inr ⟨v.1 - m, by have := v.2; omega⟩
  left_inv x := by
    rcases x with i | y
    · simp [firstEmb_apply, i.2]
    · have hge : ¬ m + y.1 < m := by omega
      simp [restEmb_apply, hge]
  right_inv v := by
    by_cases hv : v.1 < m
    · simp only [hv, ↓reduceDIte, Sum.elim_inl]
      exact Fin.ext (by simp [firstEmb_apply])
    · simp only [hv, ↓reduceDIte, Sum.elim_inr]
      exact Fin.ext (by simp [restEmb_apply]; omega)

@[simp]
theorem firstRestEquiv_inl {m n : ℕ} (h : m ≤ n) (i : Fin m) :
    firstRestEquiv h (.inl i) = firstEmb h i := by rfl

@[simp]
theorem firstRestEquiv_inr {m n : ℕ} (h : m ≤ n) (y : Fin (n - m)) :
    firstRestEquiv h (.inr y) = restEmb h y := by rfl

@[simp]
theorem firstRestEquiv_symm_firstEmb {m n : ℕ} (h : m ≤ n) (i : Fin m) :
    (firstRestEquiv h).symm (firstEmb h i) = .inl i := by
  rw [← firstRestEquiv_inl h i, (firstRestEquiv h).symm_apply_apply]

@[simp]
theorem firstRestEquiv_symm_restEmb {m n : ℕ} (h : m ≤ n) (y : Fin (n - m)) :
    (firstRestEquiv h).symm (restEmb h y) = .inr y := by
  rw [← firstRestEquiv_inr h y, (firstRestEquiv h).symm_apply_apply]

/-- Squeeze lemma for asymptotic equivalence `~[atTop]`. -/
theorem isEquivalent_of_bounds {u v l u' : ℕ → ℝ} (hv : ∀ᶠ n in atTop, 0 < v n)
    (hl : l ~[atTop] v) (hu : u' ~[atTop] v)
    (hlo : ∀ᶠ n in atTop, l n ≤ u n) (hhi : ∀ᶠ n in atTop, u n ≤ u' n) :
    u ~[atTop] v := by
  have hv0 := hv.mono fun _ h ↦ h.ne'
  have hl1 := (isEquivalent_iff_tendsto_one hv0).mp hl
  have hu1 := (isEquivalent_iff_tendsto_one hv0).mp hu
  refine (isEquivalent_iff_tendsto_one hv0).mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl1 hu1 ?_ ?_
  · filter_upwards [hv, hlo] with n hvn hln
    exact div_le_div_of_nonneg_right hln hvn.le
  · filter_upwards [hv, hhi] with n hvn hun
    exact div_le_div_of_nonneg_right hun hvn.le

/-- Positivity of the baseline asymptotic quantity `|𝒱_Q|^(n - m) * g_{n - m}`. -/
theorem base_asymp_pos {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) :
    ∀ᶠ n in atTop, 0 < (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
      (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) := by
  filter_upwards with n
  have h1 : (0 : ℝ) < (Nat.card Q.respectingVecs : ℝ) :=
    Nat.cast_pos.mpr (card_respectingVecs_pos Q)
  have h2 : (0 : ℝ) < (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) :=
    Nat.cast_pos.mpr (SimpleGraph.unlabeledGraphCount_pos (n - m))
  positivity

/-- Convert a little-o upper bound `u ≤ v + w` (`w =o v`) into `u ≤ v * (1 + ε)` with `ε → 0`. -/
theorem exists_le_one_add_eps_of_isLittleO_upper {u v w : ℕ → ℝ}
    (hv_pos : ∀ n, 0 < v n) (huv : ∀ n, u n ≤ v n + w n) (hw : w =o[atTop] v) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ ∀ n, u n ≤ v n * (1 + ε n) := by
  refine ⟨fun n ↦ max 0 (w n / v n), ?_, fun n ↦ ?_⟩
  · have h0 : Tendsto (fun n ↦ w n / v n) atTop (nhds 0) := hw.tendsto_div_nhds_zero
    simpa [max_self] using (tendsto_const_nhds (x := (0 : ℝ))).max h0
  · have hvn : 0 < v n := hv_pos n
    calc u n ≤ v n + w n := huv n
      _ = v n * (1 + w n / v n) := by field_simp [hvn.ne']
      _ ≤ v n * (1 + max 0 (w n / v n)) := by
          gcongr
          exact le_max_right _ _

/-- Convert a `(1 - o(1))` lower bound into `v * (1 - ε) ≤ u` with `ε → 0`. -/
theorem exists_one_sub_eps_le_of_eventually_ge {u v : ℕ → ℝ}
    (hv_pos : ∀ n, 0 < v n) (huv : (fun n ↦ max 0 (1 - u n / v n)) =o[atTop] fun _ ↦ (1 : ℝ)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ ∀ n, v n * (1 - ε n) ≤ u n := by
  refine ⟨fun n ↦ max 0 (1 - u n / v n), ?_, fun n ↦ ?_⟩
  · simpa using huv.tendsto_div_nhds_zero
  · have hvn : 0 < v n := hv_pos n
    have hle : 1 - u n / v n ≤ max 0 (1 - u n / v n) := le_max_right _ _
    have h1 : 1 - max 0 (1 - u n / v n) ≤ u n / v n := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 hvn.le
    calc v n * (1 - max 0 (1 - u n / v n))
        ≤ v n * (u n / v n) := hmul
      _ = u n := by field_simp [hvn.ne']

/-! ### 1. Lemma 10 (`lem:sizeS`): Cardinality of `calT` and Asymptotic Size of `calS` -/

private noncomputable def calTEquiv {m n : ℕ} (h : m ≤ n) {Q : Matrix (Fin m) (Fin m) ℝ}
    {Γ : SimpleGraph (Fin m)} (hΓ : Γ ∈ switchingGraphs Q) :
    (Fin (n - m) → Q.respectingVecs) × SimpleGraph.UnlabeledGraph (n - m) ≃ calT Q Γ n where
  toFun p := ⟨mkBlockGraph h Γ (fun y ↦ (p.1 y).1) p.2.out, by
    classical
    rw [mem_calT_iff]
    exact ⟨h, mkBlockGraph_hasQGammaSwitchingTuple h hΓ (fun y ↦ (p.1 y).2) p.2.out,
      by rw [mkBlockGraph_comap_restEmb]; exact out_mem_canonicalReps p.2⟩⟩
  invFun G :=
    (fun y ↦ ⟨outsideVec h G.1 y, outsideVec_mem_calT h G.2 y⟩,
      Quotient.mk (SimpleGraph.isoSetoid (Fin (n - m))) (G.1.comap (restEmb h)))
  left_inv p := by
    ext1
    · ext y i
      have hbin : ∀ z, Matrix.IsBinaryVec (p.1 z).1 := fun z ↦ (p.1 z).2.1
      change outsideVec h (mkBlockGraph h Γ (fun y ↦ (p.1 y).1) p.2.out) y i = (p.1 y).1 i
      rw [outsideVec_mkBlockGraph h Γ hbin p.2.out y]
    · dsimp only
      change Quotient.mk (SimpleGraph.isoSetoid (Fin (n - m)))
        ((mkBlockGraph h Γ (fun y ↦ (p.1 y).1) p.2.out).comap (restEmb h)) = p.2
      rw [mkBlockGraph_comap_restEmb, Quotient.out_eq]
  right_inv G := by
    apply Subtype.ext
    classical
    have hG := (mem_calT_iff Q Γ G.1).mp G.2
    obtain ⟨h', hGX, hrep⟩ := hG
    rw [Subsingleton.elim h' h] at hGX hrep
    rw [canonicalReps_def] at hrep
    obtain ⟨q, hq⟩ := hrep
    have hq' : Quotient.mk (SimpleGraph.isoSetoid (Fin (n - m))) (G.1.comap (restEmb h)) = q := by
      rw [← hq, Quotient.out_eq]
    dsimp only
    rw [hq', hq]
    have hstep : mkBlockGraph h Γ (fun y ↦ outsideVec h G.1 y) (G.1.comap (restEmb h)) =
        mkBlockGraph h (G.1.comap (firstEmb h)) (fun y ↦ outsideVec h G.1 y)
          (G.1.comap (restEmb h)) :=
      congrArg (fun H ↦ mkBlockGraph h H (fun y ↦ outsideVec h G.1 y) (G.1.comap (restEmb h)))
        hGX.1.symm
    exact hstep.trans (eq_mkBlockGraph h G.1).symm

/-- **Lemma 10, Part 1 (`\label{lem:sizeS}`)**: for `m ≤ n` and `Γ ∈ switchingGraphs Q`,
`|𝒯_n(Q, Γ)| = |𝒱_Q|^(n - m) * g_{n - m}`. -/
theorem card_calT {m n : ℕ} (h : m ≤ n) {Q : Matrix (Fin m) (Fin m) ℝ}
    {Γ : SimpleGraph (Fin m)} (hΓ : Γ ∈ switchingGraphs Q) :
    Nat.card (calT Q Γ n) =
      Nat.card Q.respectingVecs ^ (n - m) * SimpleGraph.unlabeledGraphCount (n - m) := by
  classical
  rw [← Nat.card_congr (calTEquiv h hΓ), Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin (n - m)), Fintype.card_fin,
    SimpleGraph.unlabeledGraphCount_def]

private noncomputable def calSEquiv {m n : ℕ} (h : m ≤ n) {Q : Matrix (Fin m) (Fin m) ℝ}
    {Γ : SimpleGraph (Fin m)} (hΓ : Γ ∈ switchingGraphs Q) :
    {f : Fin (n - m) → Q.respectingVecs // Function.Surjective f} ×
      {q : SimpleGraph.UnlabeledGraph (n - m) //
        SimpleGraph.liftUnlabeled (fun G ↦ IsAsymmetric G) q} ≃ calS Q Γ n where
  toFun p := ⟨(calTEquiv h hΓ (p.1.1, p.2.1)).1, by
    rw [mem_calS_iff]
    refine ⟨(calTEquiv h hΓ (p.1.1, p.2.1)).2, fun h' ↦ ?_⟩
    have hasym_out : IsAsymmetric p.2.1.out := by
      have hlift := p.2.2
      rw [← Quotient.out_eq p.2.1] at hlift
      exact (SimpleGraph.liftUnlabeled_mk (fun e ↦ IsAsymmetric.iso_iff e) p.2.1.out).mp hlift
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Subsingleton.elim h' h]
      change IsAsymmetric ((mkBlockGraph h Γ (fun y ↦ (p.1.1 y).1) p.2.1.out).comap (restEmb h))
      rwa [mkBlockGraph_comap_restEmb]
    · obtain ⟨y, hy⟩ := p.1.2 ⟨v, hv⟩
      rw [Subsingleton.elim h' h]
      refine ⟨y, ?_⟩
      change outsideVec h (mkBlockGraph h Γ (fun y ↦ (p.1.1 y).1) p.2.1.out) y = v
      rw [outsideVec_mkBlockGraph h Γ (fun z ↦ (p.1.1 z).2.1) p.2.1.out y]
      exact congrArg Subtype.val hy⟩
  invFun G :=
    (⟨fun y ↦ ⟨outsideVec h G.1 y, outsideVec_mem_calT h ((mem_calS_iff Q Γ G.1).mp G.2).1 y⟩,
        fun ⟨v, hv⟩ ↦ by
          obtain ⟨y, hy⟩ := (((mem_calS_iff Q Γ G.1).mp G.2).2 h).2 v hv
          exact ⟨y, Subtype.ext hy⟩⟩,
      ⟨Quotient.mk (SimpleGraph.isoSetoid (Fin (n - m))) (G.1.comap (restEmb h)), by
        rw [SimpleGraph.liftUnlabeled_mk (fun e ↦ IsAsymmetric.iso_iff e)]
        exact (((mem_calS_iff Q Γ G.1).mp G.2).2 h).1⟩)
  left_inv p := by
    ext1
    · apply Subtype.ext
      ext y i
      change outsideVec h (mkBlockGraph h Γ (fun y ↦ (p.1.1 y).1) p.2.1.out) y i = (p.1.1 y).1 i
      rw [outsideVec_mkBlockGraph h Γ (fun z ↦ (p.1.1 z).2.1) p.2.1.out y]
    · apply Subtype.ext
      dsimp only
      change Quotient.mk (SimpleGraph.isoSetoid (Fin (n - m)))
        ((mkBlockGraph h Γ (fun y ↦ (p.1.1 y).1) p.2.1.out).comap (restEmb h)) = p.2.1
      rw [mkBlockGraph_comap_restEmb, Quotient.out_eq]
  right_inv G := by
    apply Subtype.ext
    classical
    have hG := (mem_calT_iff Q Γ G.1).mp ((mem_calS_iff Q Γ G.1).mp G.2).1
    obtain ⟨h', hGX, hrep⟩ := hG
    rw [Subsingleton.elim h' h] at hGX hrep
    rw [canonicalReps_def] at hrep
    obtain ⟨q, hq⟩ := hrep
    have hq' : Quotient.mk (SimpleGraph.isoSetoid (Fin (n - m))) (G.1.comap (restEmb h)) = q := by
      rw [← hq, Quotient.out_eq]
    change mkBlockGraph h Γ (fun y ↦ outsideVec h G.1 y)
      (Quotient.mk (SimpleGraph.isoSetoid (Fin (n - m))) (G.1.comap (restEmb h))).out = G.1
    rw [hq', hq]
    have hstep : mkBlockGraph h Γ (fun y ↦ outsideVec h G.1 y) (G.1.comap (restEmb h)) =
        mkBlockGraph h (G.1.comap (firstEmb h)) (fun y ↦ outsideVec h G.1 y)
          (G.1.comap (restEmb h)) :=
      congrArg (fun H ↦ mkBlockGraph h H (fun y ↦ outsideVec h G.1 y) (G.1.comap (restEmb h)))
        hGX.1.symm
    exact hstep.trans (eq_mkBlockGraph h G.1).symm

private lemma card_nonSurjective_fun_le {α β : Type*} [Fintype α] [Fintype β]
    (_hβ : 2 ≤ Fintype.card β) :
    Nat.card {f : α → β // ¬ Function.Surjective f} ≤
      Fintype.card β * (Fintype.card β - 1) ^ Fintype.card α := by
  classical
  let bad (b : β) : Finset (α → β) := Finset.univ.filter fun f ↦ ∀ a : α, f a ≠ b
  have hsub : Finset.univ.filter (fun f : α → β ↦ ¬ Function.Surjective f) ⊆
      Finset.univ.biUnion bad := by
    intro f hf
    have hns := (Finset.mem_filter.mp hf).2
    rw [Function.Surjective] at hns
    push Not at hns
    obtain ⟨b, hb⟩ := hns
    exact Finset.mem_biUnion.mpr
      ⟨b, Finset.mem_univ b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  have hcard_bad : ∀ b : β, #(bad b) = (Fintype.card β - 1) ^ Fintype.card α := fun b ↦ by
    let e : bad b ≃ (α → {x : β // x ≠ b}) :=
      { toFun := fun f a ↦ ⟨f.1 a, (Finset.mem_filter.mp f.2).2 a⟩
        invFun := fun g ↦
          ⟨fun a ↦ (g a).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ↦ (g a).2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun]
    have hsub1 : Fintype.card {x : β // x ≠ b} = Fintype.card β - 1 := by
      simp
    rw [hsub1]
  rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]
  calc #(Finset.univ.filter fun f : α → β ↦ ¬ Function.Surjective f)
      ≤ #(Finset.univ.biUnion bad) := Finset.card_le_card hsub
    _ ≤ ∑ b : β, #(bad b) := Finset.card_biUnion_le
    _ = ∑ _b : β, (Fintype.card β - 1) ^ Fintype.card α :=
        Finset.sum_congr rfl fun b _ ↦ hcard_bad b
    _ = Fintype.card β * (Fintype.card β - 1) ^ Fintype.card α := by simp

private lemma isEquivalent_card_surjective_respectingVecs {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) :
    (fun n ↦ (Nat.card {f : Fin (n - m) → Q.respectingVecs // Function.Surjective f} : ℝ))
      ~[atTop] fun n ↦ (Nat.card Q.respectingVecs : ℝ) ^ (n - m) := by
  classical
  let _instF : Fintype Q.respectingVecs := Fintype.ofFinite Q.respectingVecs
  set V := Nat.card Q.respectingVecs
  have hVpos : 0 < V := card_respectingVecs_pos Q
  have hVeq : Fintype.card Q.respectingVecs = V := Fintype.card_eq_nat_card
  by_cases hV1 : V = 1
  · refine isEquivalent_of_tendsto_one (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    obtain ⟨_instU⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp (by rw [hVeq, hV1])
    have : Nonempty (Fin (n - m)) := ⟨⟨0, by omega⟩⟩
    have hsurj : ∀ f : Fin (n - m) → Q.respectingVecs, Function.Surjective f := fun f b ↦
      ⟨⟨0, by omega⟩, Subsingleton.elim _ _⟩
    have heq : Nat.card {f : Fin (n - m) → Q.respectingVecs // Function.Surjective f} =
        V ^ (n - m) := by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv hsurj), Nat.card_fun,
        Nat.card_eq_fintype_card (α := Fin (n - m)), Fintype.card_fin]
    rw [Pi.div_apply, heq, Nat.cast_pow, div_self (by positivity)]
  · have hV2 : 2 ≤ V := by omega
    have ho : (fun n ↦ (Nat.card {f : Fin (n - m) → Q.respectingVecs //
          ¬ Function.Surjective f} : ℝ)) =o[atTop] fun n ↦ (V : ℝ) ^ (n - m) := by
      have hr_nn : (0 : ℝ) ≤ ((V - 1 : ℕ) : ℝ) / (V : ℝ) := by positivity
      have hr_lt : ((V - 1 : ℕ) : ℝ) / (V : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : V - 1 < V)
      have hlim : Tendsto (fun k : ℕ ↦ (V : ℝ) * (((V - 1 : ℕ) : ℝ) / (V : ℝ)) ^ k)
          atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul (V : ℝ)
      refine (isLittleO_iff_tendsto' (Eventually.of_forall fun n h ↦
        False.elim ((by positivity : (0 : ℝ) < (V : ℝ) ^ (n - m)).ne' h))).mpr ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hlim.comp (tendsto_sub_atTop_nat m)) (Eventually.of_forall fun _ ↦ by positivity) ?_
      filter_upwards with n
      have hle := card_nonSurjective_fun_le (α := Fin (n - m)) (β := Q.respectingVecs)
        (by rw [hVeq]; exact hV2)
      rw [hVeq, Fintype.card_fin] at hle
      calc (Nat.card {f : Fin (n - m) → Q.respectingVecs // ¬ Function.Surjective f} : ℝ) /
            (V : ℝ) ^ (n - m)
          ≤ ((V : ℝ) * ((V - 1 : ℕ) : ℝ) ^ (n - m)) / (V : ℝ) ^ (n - m) := by
            gcongr; exact_mod_cast hle
        _ = (V : ℝ) * (((V - 1 : ℕ) : ℝ) / (V : ℝ)) ^ (n - m) := by
            rw [div_pow, mul_div_assoc]
    have hsplit : ∀ n, Nat.card {f : Fin (n - m) → Q.respectingVecs // Function.Surjective f} +
        Nat.card {f : Fin (n - m) → Q.respectingVecs // ¬ Function.Surjective f} =
        V ^ (n - m) := fun n ↦ by
      have e : {f : Fin (n - m) → Q.respectingVecs // Function.Surjective f} ⊕
          {f : Fin (n - m) → Q.respectingVecs // ¬ Function.Surjective f} ≃
          (Fin (n - m) → Q.respectingVecs) :=
        ⟨Sum.elim Subtype.val Subtype.val,
          fun f ↦ if hf : Function.Surjective f then Sum.inl ⟨f, hf⟩ else Sum.inr ⟨f, hf⟩,
          fun x ↦ by rcases x with ⟨f, hf⟩ | ⟨f, hf⟩ <;> simp [hf],
          fun f ↦ by by_cases hf : Function.Surjective f <;> simp [hf]⟩
      rw [← Nat.card_sum, Nat.card_congr e, Nat.card_fun,
        Nat.card_eq_fintype_card (α := Fin (n - m)), Fintype.card_fin]
    have heq : ((fun n ↦ (V : ℝ) ^ (n - m)) -
        fun n ↦ (Nat.card {f : Fin (n - m) → Q.respectingVecs // ¬ Function.Surjective f} : ℝ))
        =ᶠ[atTop]
        fun n ↦ (Nat.card {f : Fin (n - m) → Q.respectingVecs // Function.Surjective f} : ℝ) := by
      filter_upwards with n
      have hR : (Nat.card {f : Fin (n - m) → Q.respectingVecs // Function.Surjective f} : ℝ) +
          (Nat.card {f : Fin (n - m) → Q.respectingVecs // ¬ Function.Surjective f} : ℝ) =
          (V : ℝ) ^ (n - m) := by exact_mod_cast hsplit n
      simp only [Pi.sub_apply]
      linarith
    have hsub := (Asymptotics.IsEquivalent.refl (u := fun n ↦ (V : ℝ) ^ (n - m))).sub_isLittleO ho
    exact isEquivalent_of_bounds (Eventually.of_forall fun _ ↦ by positivity) hsub hsub
      (heq.mono fun _ e ↦ e.le) (heq.mono fun _ e ↦ e.ge)

/-- **Lemma 10, Part 2 (`\label{lem:sizeS}`)**:
`|𝒮_n(Q, Γ)| ~ |𝒱_Q|^(n - m) * g_{n - m}` as `n → ∞`. -/
theorem isEquivalent_card_calS {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {Γ : SimpleGraph (Fin m)} (hΓ : Γ ∈ switchingGraphs Q) :
    (fun n ↦ (Nat.card (calS Q Γ n) : ℝ)) ~[atTop]
      fun n ↦ (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
        (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) := by
  have hasym : (fun k ↦ (SimpleGraph.unlabeledCount
      (SimpleGraph.liftUnlabeled (fun G ↦ IsAsymmetric G)) k : ℝ)) ~[atTop]
      fun k ↦ (SimpleGraph.unlabeledGraphCount k : ℝ) :=
    isEquivalent_of_tendsto_one
      (SimpleGraph.almostAllUnlabeled_iff.mp almostAll_asymmetric_unlabeled)
  have hprod : (fun n ↦
      (Nat.card {f : Fin (n - m) → Q.respectingVecs // Function.Surjective f} : ℝ) *
      (SimpleGraph.unlabeledCount
        (SimpleGraph.liftUnlabeled (fun G ↦ IsAsymmetric G)) (n - m) : ℝ)) ~[atTop]
      fun n ↦ (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
        (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) :=
    (isEquivalent_card_surjective_respectingVecs Q).mul
      (hasym.comp_tendsto (tendsto_sub_atTop_nat m))
  have heq : (fun n ↦
      (Nat.card {f : Fin (n - m) → Q.respectingVecs // Function.Surjective f} : ℝ) *
      (SimpleGraph.unlabeledCount
        (SimpleGraph.liftUnlabeled (fun G ↦ IsAsymmetric G)) (n - m) : ℝ)) =ᶠ[atTop]
      fun n ↦ (Nat.card (calS Q Γ n) : ℝ) := by
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [← Nat.card_congr (calSEquiv hn hΓ), Nat.card_prod, Nat.cast_mul,
      SimpleGraph.unlabeledCount_def]
  exact isEquivalent_of_bounds (base_asymp_pos Q) hprod hprod
    (heq.mono fun _ e ↦ e.le) (heq.mono fun _ e ↦ e.ge)

/-! ### 2. Lemma 11 (`lem:upperbound`): Upper Bound via `Aut_Q(Γ)` Action -/

/-- Any graph `H` on `Fin n` with a `(Q, Γ)`-switching tuple `X` is isomorphic to a graph
`G ∈ calT Q Γ n`. -/
theorem exists_iso_calT_of_hasQGammaSwitchingTuple {m n : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {Γ : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)} {X : Fin m ↪ Fin n}
    (hHX : @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ H
      (Classical.decRel H.Adj) Q Γ X) :
    ∃ G ∈ calT Q Γ n, Nonempty (H ≃g G) := by
  classical
  have hm : m ≤ n := by simpa using Fintype.card_le_of_embedding X
  have hcompl_card : Fintype.card {w : Fin n // w ∉ Set.range X} = n - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_range, Fintype.card_fin, Fintype.card_fin]
  let eCompl : {w : Fin n // w ∉ Set.range X} ≃ Fin (n - m) := Fintype.equivFinOfCardEq hcompl_card
  let τ : Fin n ≃ Fin n :=
    ((SimpleGraph.splitEquiv X).symm.trans (Equiv.sumCongr (Equiv.refl (Fin m)) eCompl)).trans
      (firstRestEquiv hm)
  have hτ_X : ∀ i : Fin m, τ (X i) = firstEmb hm i := fun i ↦ by
    have hsp : (SimpleGraph.splitEquiv X).symm (X i) = Sum.inl i :=
      (SimpleGraph.splitEquiv X).symm_apply_eq.mpr rfl
    simp [τ, hsp]
  let H₁ : SimpleGraph (Fin n) := H.map τ.toEmbedding
  let e₁ : H ≃g H₁ := SimpleGraph.Iso.map τ H
  have hH₁X : H₁.HasQGammaSwitchingTuple Q Γ (firstEmb hm) := by
    have htr : X.trans τ.toEmbedding = firstEmb hm := by
      ext i; exact congrArg Fin.val (hτ_X i)
    rw [← htr]
    exact Iso.hasQGammaSwitchingTuple_comp e₁ Q Γ X hHX
  let C : SimpleGraph (Fin (n - m)) := H₁.comap (restEmb hm)
  let q : SimpleGraph.UnlabeledGraph (n - m) := Quotient.mk _ C
  obtain ⟨ρ, hρ⟩ := (SimpleGraph.isoSetoid_iff_exists_perm_map C q.out).mp
    (Quotient.exact (Quotient.out_eq q).symm)
  let ψ : Fin n ≃ Fin n :=
    ((firstRestEquiv hm).symm.trans (Equiv.sumCongr (Equiv.refl (Fin m)) ρ)).trans
      (firstRestEquiv hm)
  let G : SimpleGraph (Fin n) := H₁.map ψ.toEmbedding
  let e₂ : H₁ ≃g G := SimpleGraph.Iso.map ψ H₁
  have hψ_first : ∀ i : Fin m, ψ (firstEmb hm i) = firstEmb hm i := fun i ↦ by
    simp [ψ, firstRestEquiv_symm_firstEmb]
  have hψ_rest : ∀ y : Fin (n - m), ψ (restEmb hm y) = restEmb hm (ρ y) := fun y ↦ by
    simp [ψ, firstRestEquiv_symm_restEmb]
  have hGX : G.HasQGammaSwitchingTuple Q Γ (firstEmb hm) := by
    have htr : (firstEmb hm).trans ψ.toEmbedding = firstEmb hm := by
      ext i; exact congrArg Fin.val (hψ_first i)
    rw [← htr]
    exact Iso.hasQGammaSwitchingTuple_comp e₂ Q Γ (firstEmb hm) hH₁X
  have hG_comap : G.comap (restEmb hm) = q.out := by
    rw [← hρ]
    ext y₁ y₂
    simp only [SimpleGraph.comap_adj, G]
    have h1 : restEmb hm y₁ = ψ.toEmbedding (restEmb hm (ρ⁻¹ y₁)) := by
      change restEmb hm y₁ = ψ (restEmb hm (ρ⁻¹ y₁))
      rw [hψ_rest]
      simp
    have h2 : restEmb hm y₂ = ψ.toEmbedding (restEmb hm (ρ⁻¹ y₂)) := by
      change restEmb hm y₂ = ψ (restEmb hm (ρ⁻¹ y₂))
      rw [hψ_rest]
      simp
    rw [h1, h2, SimpleGraph.map_adj_apply]
    have hmap : (C.map ρ.toEmbedding).Adj y₁ y₂ ↔ C.Adj (ρ⁻¹ y₁) (ρ⁻¹ y₂) := by
      have hy₁ : y₁ = ρ.toEmbedding (ρ⁻¹ y₁) := by simp
      have hy₂ : y₂ = ρ.toEmbedding (ρ⁻¹ y₂) := by simp
      conv_lhs => rw [hy₁, hy₂]
      exact SimpleGraph.map_adj_apply
    exact hmap.symm
  refine ⟨G, (mem_calT_iff Q Γ G).mpr ⟨hm, hGX, ?_⟩, ⟨e₁.trans e₂⟩⟩
  rw [hG_comap]
  exact out_mem_canonicalReps q

/-- Extension of a permutation `φ` of `Fin m` to `Fin n` fixing `[n] \ [m]` pointwise. -/
def permFirst {m n : ℕ} (h : m ≤ n) (φ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  ((firstRestEquiv h).symm.trans (Equiv.sumCongr φ (Equiv.refl (Fin (n - m))))).trans
    (firstRestEquiv h)

@[simp]
theorem permFirst_firstEmb {m n : ℕ} (h : m ≤ n) (φ : Equiv.Perm (Fin m)) (i : Fin m) :
    permFirst h φ (firstEmb h i) = firstEmb h (φ i) := by
  simp [permFirst, firstRestEquiv_symm_firstEmb]

@[simp]
theorem permFirst_restEmb {m n : ℕ} (h : m ≤ n) (φ : Equiv.Perm (Fin m)) (y : Fin (n - m)) :
    permFirst h φ (restEmb h y) = restEmb h y := by
  simp [permFirst, firstRestEquiv_symm_restEmb]

theorem permFirst_mul {m n : ℕ} (h : m ≤ n) (φ ψ : Equiv.Perm (Fin m)) :
    permFirst h (φ * ψ) = permFirst h φ * permFirst h ψ := by
  ext v
  obtain ⟨s, rfl⟩ := (firstRestEquiv h).surjective v
  rcases s with i | y <;> simp

theorem permFirst_one {m n : ℕ} (h : m ≤ n) :
    permFirst h (1 : Equiv.Perm (Fin m)) = 1 := by
  ext v
  obtain ⟨s, rfl⟩ := (firstRestEquiv h).surjective v
  rcases s with i | y <;> simp

/-- Action of `Γ.autQ Q` on `calT Q Γ n` via `permFirst`. -/
theorem map_permFirst_mem_calT {m n : ℕ} (h : m ≤ n) {Q : Matrix (Fin m) (Fin m) ℝ}
    {Γ : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)} (hG : G ∈ calT Q Γ n)
    (φ : Γ ≃g Γ) (hφ : Set.MapsTo (SimpleGraph.permVecAct φ.toEquiv) Q.respectingVecs
      Q.respectingVecs) :
    G.map (permFirst h φ.toEquiv).toEmbedding ∈ calT Q Γ n := by
  classical
  let τ := permFirst h φ.toEquiv
  let G' := G.map τ.toEmbedding
  obtain ⟨h', hGX, hrep⟩ := (mem_calT_iff Q Γ G).mp hG
  rw [Subsingleton.elim h' h] at hGX hrep
  have hG'X : G'.HasQGammaSwitchingTuple Q Γ (firstEmb h) := by
    refine ⟨?_, ?_, fun w hw ↦ ?_⟩
    · ext i j
      simp only [SimpleGraph.comap_adj]
      have hGij : G.Adj (firstEmb h (φ.symm i)) (firstEmb h (φ.symm j)) ↔
          Γ.Adj (φ.symm i) (φ.symm j) := by
        change (G.comap (firstEmb h)).Adj (φ.symm i) (φ.symm j) ↔ Γ.Adj (φ.symm i) (φ.symm j)
        rw [hGX.1]
      have hmap : G'.Adj (firstEmb h i) (firstEmb h j) ↔
          G.Adj (firstEmb h (φ.symm i)) (firstEmb h (φ.symm j)) := by
        have hi : firstEmb h i = τ.toEmbedding (firstEmb h (φ.symm i)) := by
          change firstEmb h i = permFirst h φ.toEquiv (firstEmb h (φ.symm i))
          rw [permFirst_firstEmb]; simp
        have hj : firstEmb h j = τ.toEmbedding (firstEmb h (φ.symm j)) := by
          change firstEmb h j = permFirst h φ.toEquiv (firstEmb h (φ.symm j))
          rw [permFirst_firstEmb]; simp
        rw [hi, hj]
        exact SimpleGraph.map_adj_apply
      rw [hmap, hGij]
      exact φ.symm.map_rel_iff
    · have hadj : (G'.comap (firstEmb h)).adjMatrix ℝ = (G.comap (firstEmb h)).adjMatrix ℝ := by
        ext i j
        have hcom : G'.comap (firstEmb h) = Γ := by
          ext a b
          change G'.Adj (firstEmb h a) (firstEmb h b) ↔ Γ.Adj a b
          have hGij : G.Adj (firstEmb h (φ.symm a)) (firstEmb h (φ.symm b)) ↔
              Γ.Adj (φ.symm a) (φ.symm b) := by
            change (G.comap (firstEmb h)).Adj (φ.symm a) (φ.symm b) ↔ Γ.Adj (φ.symm a) (φ.symm b)
            rw [hGX.1]
          have ha : firstEmb h a = τ.toEmbedding (firstEmb h (φ.symm a)) := by
            change firstEmb h a = permFirst h φ.toEquiv (firstEmb h (φ.symm a))
            rw [permFirst_firstEmb]; simp
          have hb : firstEmb h b = τ.toEmbedding (firstEmb h (φ.symm b)) := by
            change firstEmb h b = permFirst h φ.toEquiv (firstEmb h (φ.symm b))
            rw [permFirst_firstEmb]; simp
          rw [ha, hb, SimpleGraph.map_adj_apply, hGij]
          exact φ.symm.map_rel_iff
        simp [SimpleGraph.adjMatrix_apply, hcom, hGX.1]
      rw [Matrix.isSwitchingGraph_iff, Matrix.switchedAdjMatrix_def, hadj,
        ← Matrix.switchedAdjMatrix_def, ← Matrix.isSwitchingGraph_iff]
      exact hGX.2.1
    · rw [← Set.mem_compl_iff, ← range_restEmb_eq_compl h] at hw
      obtain ⟨y, rfl⟩ := hw
      have hvec : (fun i ↦ if G'.Adj (firstEmb h i) (restEmb h y) then (1 : ℝ) else 0) =
          SimpleGraph.permVecAct φ.toEquiv (outsideVec h G y) := by
        ext i
        rw [SimpleGraph.permVecAct_apply, outsideVec_apply]
        have hadj : G'.Adj (firstEmb h i) (restEmb h y) ↔
            G.Adj (firstEmb h (φ.toEquiv⁻¹ i)) (restEmb h y) := by
          have hi : firstEmb h i = τ.toEmbedding (firstEmb h (φ.toEquiv⁻¹ i)) := by
            change firstEmb h i = permFirst h φ.toEquiv (firstEmb h (φ.toEquiv⁻¹ i))
            rw [permFirst_firstEmb]; simp
          have hy : restEmb h y = τ.toEmbedding (restEmb h y) := by
            change restEmb h y = permFirst h φ.toEquiv (restEmb h y)
            rw [permFirst_restEmb]
          conv_lhs => rw [hi, hy]
          exact SimpleGraph.map_adj_apply
        exact if_congr hadj rfl rfl
      rw [hvec]
      exact hφ (outsideVec_mem_respectingVecs h hGX y)
  refine (mem_calT_iff Q Γ G').mpr ⟨h, hG'X, ?_⟩
  have hcom_rest : G'.comap (restEmb h) = G.comap (restEmb h) := by
    ext y₁ y₂
    have h1 : restEmb h y₁ = τ.toEmbedding (restEmb h y₁) := by
      change restEmb h y₁ = permFirst h φ.toEquiv (restEmb h y₁)
      rw [permFirst_restEmb]
    have h2 : restEmb h y₂ = τ.toEmbedding (restEmb h y₂) := by
      change restEmb h y₂ = permFirst h φ.toEquiv (restEmb h y₂)
      rw [permFirst_restEmb]
    change G'.Adj (restEmb h y₁) (restEmb h y₂) ↔ G.Adj (restEmb h y₁) (restEmb h y₂)
    conv_lhs => rw [h1, h2]
    exact SimpleGraph.map_adj_apply
  rwa [hcom_rest]

/-- Action of `Γ.autQ Q` on `calS Q Γ n` via `permFirst`. -/
theorem map_permFirst_mem_calS {m n : ℕ} (h : m ≤ n) {Q : Matrix (Fin m) (Fin m) ℝ}
    {Γ : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)} (hG : G ∈ calS Q Γ n)
    (φ : Γ.autQ Q) :
    G.map (permFirst h φ.1.toEquiv).toEmbedding ∈ calS Q Γ n := by
  classical
  obtain ⟨hGT, hrest⟩ := (mem_calS_iff Q Γ G).mp hG
  have hmemT := map_permFirst_mem_calT h hGT φ.1 φ.2
  refine (mem_calS_iff Q Γ _).mpr ⟨hmemT, fun h' ↦ ?_⟩
  rw [Subsingleton.elim h' h]
  have hcom_rest : (G.map (permFirst h φ.1.toEquiv).toEmbedding).comap (restEmb h) =
      G.comap (restEmb h) := by
    ext y₁ y₂
    have h1 : restEmb h y₁ = (permFirst h φ.1.toEquiv).toEmbedding (restEmb h y₁) := by
      change restEmb h y₁ = permFirst h φ.1.toEquiv (restEmb h y₁)
      rw [permFirst_restEmb]
    have h2 : restEmb h y₂ = (permFirst h φ.1.toEquiv).toEmbedding (restEmb h y₂) := by
      change restEmb h y₂ = permFirst h φ.1.toEquiv (restEmb h y₂)
      rw [permFirst_restEmb]
    change (G.map (permFirst h φ.1.toEquiv).toEmbedding).Adj (restEmb h y₁) (restEmb h y₂) ↔
      G.Adj (restEmb h y₁) (restEmb h y₂)
    conv_lhs => rw [h1, h2]
    exact SimpleGraph.map_adj_apply
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [hcom_rest]; exact (hrest h).1
  · have hinv : SimpleGraph.permVecAct φ.1.toEquiv⁻¹ v ∈ Q.respectingVecs :=
      (Subgroup.inv_mem _ φ.2) hv
    obtain ⟨y, hy⟩ := (hrest h).2 (SimpleGraph.permVecAct φ.1.toEquiv⁻¹ v) hinv
    refine ⟨y, ?_⟩
    ext i
    rw [outsideVec_apply]
    have hadj : (G.map (permFirst h φ.1.toEquiv).toEmbedding).Adj (firstEmb h i) (restEmb h y) ↔
        G.Adj (firstEmb h (φ.1.toEquiv⁻¹ i)) (restEmb h y) := by
      have h1 : firstEmb h i =
          (permFirst h φ.1.toEquiv).toEmbedding (firstEmb h (φ.1.toEquiv⁻¹ i)) := by
        change firstEmb h i = permFirst h φ.1.toEquiv (firstEmb h (φ.1.toEquiv⁻¹ i))
        rw [permFirst_firstEmb]
        simp
      have h2 : restEmb h y = (permFirst h φ.1.toEquiv).toEmbedding (restEmb h y) := by
        change restEmb h y = permFirst h φ.1.toEquiv (restEmb h y)
        rw [permFirst_restEmb]
      conv_lhs => rw [h1, h2]
      exact SimpleGraph.map_adj_apply
    have hvi : v i = outsideVec h G y (φ.1.toEquiv⁻¹ i) := by
      have hy' := congrFun hy (φ.1.toEquiv⁻¹ i)
      simpa [SimpleGraph.permVecAct_apply] using hy'.symm
    rw [hvi, outsideVec_apply]
    exact if_congr hadj rfl rfl

@[instance_reducible]
private def autQMulActionCalS {m n : ℕ} (h : m ≤ n) (Q : Matrix (Fin m) (Fin m) ℝ)
    (Γ : SimpleGraph (Fin m)) : MulAction (Γ.autQ Q) (calS Q Γ n) where
  smul φ G := ⟨G.1.map (permFirst h φ.1.toEquiv).toEmbedding, map_permFirst_mem_calS h G.2 φ⟩
  one_smul G := Subtype.ext <| by
    change G.1.map (permFirst h (1 : Γ ≃g Γ).toEquiv).toEmbedding = G.1
    have h1 : permFirst h (1 : Γ ≃g Γ).toEquiv = 1 := permFirst_one h
    rw [h1]
    ext u v
    exact SimpleGraph.map_adj_apply (f := (1 : Equiv.Perm (Fin n)).toEmbedding)
  mul_smul φ ψ G := Subtype.ext <| by
    change G.1.map (permFirst h (φ.1 * ψ.1).toEquiv).toEmbedding =
      (G.1.map (permFirst h ψ.1.toEquiv).toEmbedding).map (permFirst h φ.1.toEquiv).toEmbedding
    have hm : (φ.1 * ψ.1).toEquiv = φ.1.toEquiv * ψ.1.toEquiv := rfl
    rw [hm, permFirst_mul, SimpleGraph.map_map]
    ext u v
    change (G.1.map (permFirst h φ.1.toEquiv * permFirst h ψ.1.toEquiv).toEmbedding).Adj u v ↔
      (G.1.map ((permFirst h ψ.1.toEquiv).toEmbedding.trans
        (permFirst h φ.1.toEquiv).toEmbedding)).Adj u v
    rfl

private lemma autQ_card_le_isoClass_calS {m n : ℕ} (h : m ≤ n) {Q : Matrix (Fin m) (Fin m) ℝ}
    {Γ : SimpleGraph (Fin m)} (hdist : SimpleGraph.IsDistinguishing Q Γ)
    (G : calS Q Γ n) :
    Nat.card (Γ.autQ Q) ≤ Nat.card {H : calS Q Γ n // Nonempty (G.1 ≃g H.1)} := by
  classical
  let f : Γ.autQ Q → {H : calS Q Γ n // Nonempty (G.1 ≃g H.1)} := fun φ ↦
    ⟨⟨G.1.map (permFirst h φ.1.toEquiv).toEmbedding, map_permFirst_mem_calS h G.2 φ⟩,
      ⟨SimpleGraph.Iso.map (permFirst h φ.1.toEquiv) G.1⟩⟩
  have hinj : Function.Injective f := fun φ₁ φ₂ heq ↦ by
    have hmap : G.1.map (permFirst h φ₁.1.toEquiv).toEmbedding =
        G.1.map (permFirst h φ₂.1.toEquiv).toEmbedding := congrArg (fun x ↦ x.1.1) heq
    have hfix : ∀ v ∈ Q.respectingVecs,
        SimpleGraph.permVecAct (φ₂.1⁻¹ * φ₁.1).toEquiv v = v := fun v hv ↦ by
      obtain ⟨y, hy⟩ := (((mem_calS_iff Q Γ G.1).mp G.2).2 h).2 v hv
      ext i
      rw [← hy, SimpleGraph.permVecAct_apply]
      have hadj : G.1.Adj (firstEmb h ((φ₂.1⁻¹ * φ₁.1).toEquiv⁻¹ i)) (restEmb h y) ↔
          G.1.Adj (firstEmb h i) (restEmb h y) := by
        have hm1 : (G.1.map (permFirst h φ₁.1.toEquiv).toEmbedding).Adj
            (firstEmb h (φ₂.1.toEquiv i)) (restEmb h y) ↔
            G.1.Adj (firstEmb h ((φ₁.1.toEquiv⁻¹ * φ₂.1.toEquiv) i)) (restEmb h y) := by
          have hs : permFirst h φ₁.1.toEquiv (firstEmb h ((φ₁.1.toEquiv⁻¹ * φ₂.1.toEquiv) i)) =
              firstEmb h (φ₂.1.toEquiv i) := by
            rw [permFirst_firstEmb]
            simp
          conv_lhs => rw [← hs, ← permFirst_restEmb h φ₁.1.toEquiv y]
          exact SimpleGraph.map_adj_apply
        have hm2 : (G.1.map (permFirst h φ₂.1.toEquiv).toEmbedding).Adj
            (firstEmb h (φ₂.1.toEquiv i)) (restEmb h y) ↔
            G.1.Adj (firstEmb h i) (restEmb h y) := by
          have h1 : firstEmb h (φ₂.1.toEquiv i) =
              (permFirst h φ₂.1.toEquiv).toEmbedding (firstEmb h i) := by
            change firstEmb h (φ₂.1.toEquiv i) = permFirst h φ₂.1.toEquiv (firstEmb h i)
            rw [permFirst_firstEmb]
          have h2 : restEmb h y = (permFirst h φ₂.1.toEquiv).toEmbedding (restEmb h y) := by
            change restEmb h y = permFirst h φ₂.1.toEquiv (restEmb h y)
            rw [permFirst_restEmb]
          conv_lhs => rw [h1, h2]
          exact SimpleGraph.map_adj_apply
        rw [hmap] at hm1
        have hinv : (φ₂.1⁻¹ * φ₁.1).toEquiv⁻¹ = φ₁.1.toEquiv⁻¹ * φ₂.1.toEquiv := by
          ext j; rfl
        rw [hinv]
        exact hm1.symm.trans hm2
      rw [outsideVec_apply, outsideVec_apply]
      exact if_congr hadj rfl rfl
    have h1 := hdist (φ₂.1⁻¹ * φ₁.1) (Subgroup.mul_mem _ (Subgroup.inv_mem _ φ₂.2) φ₁.2) hfix
    have h2 : φ₂.1 = φ₁.1 := by
      have := congrArg (φ₂.1 * ·) h1
      simpa using this.symm
    exact Subtype.ext h2.symm
  exact Nat.card_le_card_of_injective f hinj

/-- **Lemma 11 (`\label{lem:upperbound}`)**: assuming `Γ ∈ switchingGraphs Q` and
`SimpleGraph.IsDistinguishing Q Γ`,
`qGammaMateCount Q Γ n ≤ (1 / |Aut_Q(Γ)|) * |𝒱_Q|^(n - m) * g_{n - m} * (1 + ε_n)`
with `ε_n → 0`. -/
theorem qGammaMateCount_upperBound {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {Γ : SimpleGraph (Fin m)} (hΓ : Γ ∈ switchingGraphs Q)
    (hdist : SimpleGraph.IsDistinguishing Q Γ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ ∀ n,
      (qGammaMateCount Q Γ n : ℝ) ≤
        (1 / (Nat.card (Γ.autQ Q) : ℝ)) *
          (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
          (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) * (1 + ε n) := by
  classical
  have hcard_bound : ∀ n, m ≤ n →
      qGammaMateCount Q Γ n * Nat.card (Γ.autQ Q) ≤
        Nat.card (calS Q Γ n) +
          Nat.card (Γ.autQ Q) * (Nat.card (calT Q Γ n) - Nat.card (calS Q Γ n)) := by
    intro n hm
    let A₁ := {q : SimpleGraph.UnlabeledGraph n //
      SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ) q ∧
        ∃ G ∈ calS Q Γ n, Quotient.mk (SimpleGraph.isoSetoid (Fin n)) G = q}
    let A₂ := {q : SimpleGraph.UnlabeledGraph n //
      SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ) q ∧
        ¬ ∃ G ∈ calS Q Γ n, Quotient.mk (SimpleGraph.isoSetoid (Fin n)) G = q}
    have hsplit : qGammaMateCount Q Γ n = Nat.card A₁ + Nat.card A₂ := by
      rw [qGammaMateCount_def, SimpleGraph.unlabeledCount_def]
      have e : {q : SimpleGraph.UnlabeledGraph n //
          SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ) q} ≃ A₁ ⊕ A₂ :=
        { toFun := fun q ↦
            if hq : ∃ G ∈ calS Q Γ n, Quotient.mk _ G = q.1 then Sum.inl ⟨q.1, q.2, hq⟩
            else Sum.inr ⟨q.1, q.2, hq⟩
          invFun := Sum.elim (fun q ↦ ⟨q.1, q.2.1⟩) (fun q ↦ ⟨q.1, q.2.1⟩)
          left_inv := fun q ↦ by by_cases hq : ∃ G ∈ calS Q Γ n, Quotient.mk _ G = q.1 <;> simp [hq]
          right_inv := fun x ↦ by rcases x with ⟨q, _, hq⟩ | ⟨q, _, hq⟩ <;> simp [hq] }
      rw [Nat.card_congr e, Nat.card_sum]
    have hA₁ : Nat.card A₁ * Nat.card (Γ.autQ Q) ≤ Nat.card (calS Q Γ n) := by
      let rep : A₁ → calS Q Γ n := fun q ↦ ⟨q.2.2.choose, q.2.2.choose_spec.1⟩
      let fib : (Σ q : A₁, {H : calS Q Γ n // Nonempty ((rep q).1 ≃g H.1)}) → calS Q Γ n :=
        fun p ↦ p.2.1
      have hfib_inj : Function.Injective fib := by
        rintro ⟨q₁, H₁, h1⟩ ⟨q₂, H₂, h2⟩ hEq
        have hH : H₁ = H₂ := Subtype.ext (congrArg Subtype.val hEq)
        subst hH
        have hq : q₁ = q₂ := Subtype.ext <| by
          rw [← q₁.2.2.choose_spec.2, ← q₂.2.2.choose_spec.2]
          exact Quotient.sound (s := SimpleGraph.isoSetoid (Fin n)) ⟨h1.some.trans h2.some.symm⟩
        subst hq
        rfl
      have hle_fib : Nat.card A₁ * Nat.card (Γ.autQ Q) ≤
          ∑ q : A₁, Nat.card {H : calS Q Γ n // Nonempty ((rep q).1 ≃g H.1)} := by
        calc Nat.card A₁ * Nat.card (Γ.autQ Q)
            = ∑ _q : A₁, Nat.card (Γ.autQ Q) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_eq_nat_card]
          _ ≤ ∑ q : A₁, Nat.card {H : calS Q Γ n // Nonempty ((rep q).1 ≃g H.1)} :=
              Finset.sum_le_sum fun q _ ↦ autQ_card_le_isoClass_calS hm hdist (rep q)
      have hcard_sigma :
          (∑ q : A₁, Nat.card {H : calS Q Γ n // Nonempty ((rep q).1 ≃g H.1)}) =
          Nat.card (Σ q : A₁, {H : calS Q Γ n // Nonempty ((rep q).1 ≃g H.1)}) := by
        rw [Nat.card_sigma]
      exact hle_fib.trans (hcard_sigma ▸ Nat.card_le_card_of_injective fib hfib_inj)
    have hA₂ : Nat.card A₂ ≤ Nat.card (calT Q Γ n) - Nat.card (calS Q Γ n) := by
      have hinj : ∀ q : A₂, ∃ G ∈ calT Q Γ n \ calS Q Γ n,
          Quotient.mk (SimpleGraph.isoSetoid (Fin n)) G = q.1 := fun q ↦ by
        obtain ⟨H, hHq, hHmate⟩ := q.2.1
        rw [hasCospectralMateViaQGamma_iff] at hHmate
        obtain ⟨X, hHX, _⟩ := hHmate
        obtain ⟨G, hGT, ⟨e⟩⟩ := exists_iso_calT_of_hasQGammaSwitchingTuple hHX
        have hG_q : Quotient.mk (SimpleGraph.isoSetoid (Fin n)) G = q.1 :=
          (Quotient.sound (s := SimpleGraph.isoSetoid (Fin n)) ⟨e.symm⟩).trans hHq
        refine ⟨G, ⟨hGT, fun hGS ↦ q.2.2 ⟨G, hGS, hG_q⟩⟩, hG_q⟩
      let g : A₂ → ↑(calT Q Γ n \ calS Q Γ n) := fun q ↦
        ⟨(hinj q).choose, (hinj q).choose_spec.1⟩
      have hg_inj : Function.Injective g := fun q₁ q₂ hEq ↦ Subtype.ext <| by
        rw [← (hinj q₁).choose_spec.2, ← (hinj q₂).choose_spec.2]
        have hG : (hinj q₁).choose = (hinj q₂).choose := congrArg Subtype.val hEq
        rw [hG]
      have hsdiff : Nat.card ↑(calT Q Γ n \ calS Q Γ n) =
          Nat.card (calT Q Γ n) - Nat.card (calS Q Γ n) := by
        let Tfin := Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ G ∈ calT Q Γ n)
        let Sfin := Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ G ∈ calS Q Γ n)
        have hST : Sfin ⊆ Tfin := fun G hG ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, calS_subset_calT Q Γ n (Finset.mem_filter.mp hG).2⟩
        have h1 : Nat.card ↑(calT Q Γ n \ calS Q Γ n) = #(Tfin \ Sfin) := by
          rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]
          congr 1; ext G; simp [Tfin, Sfin]
        have h2 : Nat.card (calT Q Γ n) = #Tfin := by
          rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]
        have h3 : Nat.card (calS Q Γ n) = #Sfin := by
          rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]
        rw [h1, h2, h3, Finset.card_sdiff_of_subset hST]
      exact (Nat.card_le_card_of_injective g hg_inj).trans_eq hsdiff
    rw [hsplit, add_mul, mul_comm (Nat.card A₂)]
    exact Nat.add_le_add hA₁ (Nat.mul_le_mul_left _ hA₂)
  let base : ℕ → ℝ := fun n ↦ (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
    (SimpleGraph.unlabeledGraphCount (n - m) : ℝ)
  have hbase_pos : ∀ n, 0 < base n := fun n ↦ by
    have h1 : (0 : ℝ) < Nat.card Q.respectingVecs :=
      Nat.cast_pos.mpr (card_respectingVecs_pos Q)
    have h2 : (0 : ℝ) < SimpleGraph.unlabeledGraphCount (n - m) :=
      Nat.cast_pos.mpr (SimpleGraph.unlabeledGraphCount_pos _)
    exact mul_pos (pow_pos h1 _) h2
  have : Finite (Γ ≃g Γ) := Finite.of_injective _ RelIso.toEquiv_injective
  have haut_pos : (0 : ℝ) < Nat.card (Γ.autQ Q) := Nat.cast_pos.mpr Nat.card_pos
  let v : ℕ → ℝ := fun n ↦ (1 / (Nat.card (Γ.autQ Q) : ℝ)) *
    (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
    (SimpleGraph.unlabeledGraphCount (n - m) : ℝ)
  have hv_eq : ∀ n, v n = (1 / (Nat.card (Γ.autQ Q) : ℝ)) * base n := fun n ↦ by
    dsimp [v, base]; ring
  have hv_pos : ∀ n, 0 < v n := fun n ↦ by
    rw [hv_eq n]; exact mul_pos (by positivity) (hbase_pos n)
  let err : ℕ → ℝ := fun n ↦ if n < m then (qGammaMateCount Q Γ n : ℝ)
    else (1 / (Nat.card (Γ.autQ Q) : ℝ)) * max 0 ((Nat.card (calS Q Γ n) : ℝ) - base n) +
      ((Nat.card (calT Q Γ n) : ℝ) - (Nat.card (calS Q Γ n) : ℝ))
  have herr_o : err =o[atTop] v := by
    have hS : (fun n ↦ max 0 ((Nat.card (calS Q Γ n) : ℝ) - base n)) =o[atTop] base := by
      have hle : (fun n ↦ (Nat.card (calS Q Γ n) : ℝ) - base n) =o[atTop] base :=
        (isEquivalent_card_calS hΓ).isLittleO
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      filter_upwards [Asymptotics.isLittleO_iff.mp hle hc] with n hn
      rw [Real.norm_of_nonneg (le_max_left _ _), Real.norm_of_nonneg (hbase_pos n).le]
      rw [Real.norm_of_nonneg (hbase_pos n).le] at hn
      exact max_le (by positivity) (le_trans (le_abs_self _) hn)
    have hTS : (fun n ↦ (Nat.card (calT Q Γ n) : ℝ) - (Nat.card (calS Q Γ n) : ℝ)) =o[atTop]
        base := by
      have hT_asym : (fun n ↦ (Nat.card (calT Q Γ n) : ℝ)) ~[atTop] base :=
        isEquivalent_of_tendsto_one (tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop m] with n hn
          rw [Pi.div_apply, card_calT hn hΓ, Nat.cast_mul, Nat.cast_pow,
            div_self (hbase_pos n).ne']))
      have hsub_eq : (fun n ↦ (Nat.card (calT Q Γ n) : ℝ) - (Nat.card (calS Q Γ n) : ℝ)) =
          ((fun n ↦ (Nat.card (calT Q Γ n) : ℝ)) - base) -
            ((fun n ↦ (Nat.card (calS Q Γ n) : ℝ)) - base) := by
        ext n; simp [sub_sub_sub_cancel_right]
      rw [hsub_eq]
      exact hT_asym.isLittleO.sub (isEquivalent_card_calS hΓ).isLittleO
    have herr_base : err =o[atTop] base := by
      have hsum : (fun n ↦ (1 / (Nat.card (Γ.autQ Q) : ℝ)) *
          max 0 ((Nat.card (calS Q Γ n) : ℝ) - base n) +
          ((Nat.card (calT Q Γ n) : ℝ) - (Nat.card (calS Q Γ n) : ℝ))) =o[atTop] base :=
        (hS.const_mul_left _).add hTS
      refine hsum.congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop m] with n hn
      simp [err, not_lt.mpr hn]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    have hc' : 0 < c * (1 / (Nat.card (Γ.autQ Q) : ℝ)) := by positivity
    filter_upwards [Asymptotics.isLittleO_iff.mp herr_base hc'] with n hn
    calc ‖err n‖ ≤ c * (1 / (Nat.card (Γ.autQ Q) : ℝ)) * ‖base n‖ := hn
      _ = c * ‖v n‖ := by
          rw [Real.norm_of_nonneg (hbase_pos n).le, Real.norm_of_nonneg (hv_pos n).le, hv_eq n]
          ring
  refine exists_le_one_add_eps_of_isLittleO_upper hv_pos (fun n ↦ ?_) herr_o
  by_cases hnm : n < m
  · have hv_nn : 0 ≤ v n := (hv_pos n).le
    change (qGammaMateCount Q Γ n : ℝ) ≤ v n + err n
    simp [err, hnm, hv_nn]
  · have hm : m ≤ n := not_lt.mp hnm
    have hb_nat := hcard_bound n hm
    have hST : Nat.card (calS Q Γ n) ≤ Nat.card (calT Q Γ n) :=
      Nat.card_le_card_of_injective
        (fun x : calS Q Γ n ↦ ⟨x.1, calS_subset_calT Q Γ n x.2⟩)
        (fun _ _ h ↦ Subtype.ext (by dsimp only at h; exact Subtype.mk.inj h))
    have hb_real : (qGammaMateCount Q Γ n : ℝ) * (Nat.card (Γ.autQ Q) : ℝ) ≤
        (Nat.card (calS Q Γ n) : ℝ) +
          (Nat.card (Γ.autQ Q) : ℝ) *
            ((Nat.card (calT Q Γ n) : ℝ) - (Nat.card (calS Q Γ n) : ℝ)) := by
      have hcast : ((Nat.card (calT Q Γ n) - Nat.card (calS Q Γ n) : ℕ) : ℝ) =
          (Nat.card (calT Q Γ n) : ℝ) - (Nat.card (calS Q Γ n) : ℝ) := Nat.cast_sub hST
      have hreal : ((qGammaMateCount Q Γ n * Nat.card (Γ.autQ Q) : ℕ) : ℝ) ≤
          ((Nat.card (calS Q Γ n) +
            Nat.card (Γ.autQ Q) * (Nat.card (calT Q Γ n) - Nat.card (calS Q Γ n)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hb_nat
      push_cast at hreal
      rwa [hcast] at hreal
    have hdiv : (qGammaMateCount Q Γ n : ℝ) ≤
        (1 / (Nat.card (Γ.autQ Q) : ℝ)) * (Nat.card (calS Q Γ n) : ℝ) +
          ((Nat.card (calT Q Γ n) : ℝ) - (Nat.card (calS Q Γ n) : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hb_real
        (by positivity : (0 : ℝ) ≤ 1 / (Nat.card (Γ.autQ Q) : ℝ))
      calc (qGammaMateCount Q Γ n : ℝ)
          = (1 / (Nat.card (Γ.autQ Q) : ℝ)) *
              ((qGammaMateCount Q Γ n : ℝ) * (Nat.card (Γ.autQ Q) : ℝ)) := by
            field_simp [haut_pos.ne']
        _ ≤ (1 / (Nat.card (Γ.autQ Q) : ℝ)) *
              ((Nat.card (calS Q Γ n) : ℝ) +
                (Nat.card (Γ.autQ Q) : ℝ) *
                  ((Nat.card (calT Q Γ n) : ℝ) - (Nat.card (calS Q Γ n) : ℝ))) := hmul
        _ = (1 / (Nat.card (Γ.autQ Q) : ℝ)) * (Nat.card (calS Q Γ n) : ℝ) +
              ((Nat.card (calT Q Γ n) : ℝ) - (Nat.card (calS Q Γ n) : ℝ)) := by
            field_simp [haut_pos.ne']
    have hmax : (Nat.card (calS Q Γ n) : ℝ) ≤
        base n + max 0 ((Nat.card (calS Q Γ n) : ℝ) - base n) := by
      linarith [le_max_right (0 : ℝ) ((Nat.card (calS Q Γ n) : ℝ) - base n)]
    change (qGammaMateCount Q Γ n : ℝ) ≤ v n + err n
    dsimp [v, err]
    rw [ite_eq_right_iff.mpr (absurd · hnm)]
    calc (qGammaMateCount Q Γ n : ℝ)
        ≤ (1 / (Nat.card (Γ.autQ Q) : ℝ)) * (Nat.card (calS Q Γ n) : ℝ) +
            ((Nat.card (calT Q Γ n) : ℝ) - (Nat.card (calS Q Γ n) : ℝ)) := hdiv
      _ ≤ (1 / (Nat.card (Γ.autQ Q) : ℝ)) *
            (base n + max 0 ((Nat.card (calS Q Γ n) : ℝ) - base n)) +
            ((Nat.card (calT Q Γ n) : ℝ) - (Nat.card (calS Q Γ n) : ℝ)) := by
          gcongr
      _ = (1 / (Nat.card (Γ.autQ Q) : ℝ)) * base n +
            ((1 / (Nat.card (Γ.autQ Q) : ℝ)) * max 0 ((Nat.card (calS Q Γ n) : ℝ) - base n) +
              ((Nat.card (calT Q Γ n) : ℝ) - (Nat.card (calS Q Γ n) : ℝ))) := by ring
      _ = (1 / (Nat.card (Γ.autQ Q) : ℝ)) *
            (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
            (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) +
            ((1 / (Nat.card (Γ.autQ Q) : ℝ)) * max 0 ((Nat.card (calS Q Γ n) : ℝ) - base n) +
              ((Nat.card (calT Q Γ n) : ℝ) - (Nat.card (calS Q Γ n) : ℝ))) := by
            rw [← hv_eq n]

/-- Every unlabeled graph counted by `qGammaMateCount Q Γ n` has a representative in
`calT Q Γ n`. -/
theorem qGammaMateCount_le_card_calT {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (Γ : SimpleGraph (Fin m)) (n : ℕ) :
    qGammaMateCount Q Γ n ≤ Nat.card (calT Q Γ n) := by
  classical
  rw [qGammaMateCount_def, SimpleGraph.unlabeledCount_def]
  have hex : ∀ q : {q : SimpleGraph.UnlabeledGraph n //
      SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ) q},
      ∃ G ∈ calT Q Γ n, Quotient.mk (SimpleGraph.isoSetoid (Fin n)) G = q.1 := by
    intro q
    obtain ⟨H, hHq, hHmate⟩ := q.2
    rw [hasCospectralMateViaQGamma_iff] at hHmate
    obtain ⟨X, hHX, _⟩ := hHmate
    obtain ⟨G, hGT, ⟨e⟩⟩ := exists_iso_calT_of_hasQGammaSwitchingTuple hHX
    exact ⟨G, hGT, (Quotient.sound (s := SimpleGraph.isoSetoid (Fin n)) ⟨e.symm⟩).trans hHq⟩
  let f : {q : SimpleGraph.UnlabeledGraph n //
      SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ) q} →
      calT Q Γ n := fun q ↦ ⟨(hex q).choose, (hex q).choose_spec.1⟩
  have hf_inj : Function.Injective f := fun q₁ q₂ hEq ↦ Subtype.ext <| by
    rw [← (hex q₁).choose_spec.2, ← (hex q₂).choose_spec.2]
    exact congrArg (fun x : calT Q Γ n ↦ Quotient.mk (SimpleGraph.isoSetoid (Fin n)) x.1) hEq
  exact Nat.card_le_card_of_injective f hf_inj

/-- **Remark after Lemma 11 (`paper_enumeration.tex`, line 520)**: without assuming that
`(Q, Γ)`-switching is distinguishing, `qGammaMateCount` still satisfies the upper bound
`|𝒱_Q|^(n - m) * g_{n - m} * (1 + ε_n)` with `ε_n → 0`. -/
theorem qGammaMateCount_upperBound_without_distinguishing {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {Γ : SimpleGraph (Fin m)} (hΓ : Γ ∈ switchingGraphs Q) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ ∀ n,
      (qGammaMateCount Q Γ n : ℝ) ≤
        (Nat.card Q.respectingVecs : ℝ) ^ (n - m) *
          (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) * (1 + ε n) := by
  refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun n ↦ ?_⟩
  rw [add_zero, mul_one]
  by_cases hnm : n < m
  · have h0 : qGammaMateCount Q Γ n = 0 := by
      by_contra hne
      have hpos : 0 < qGammaMateCount Q Γ n := Nat.pos_of_ne_zero hne
      rw [qGammaMateCount_def, SimpleGraph.unlabeledCount_def] at hpos
      obtain ⟨⟨q, H, _, hHmate⟩⟩ := Nat.card_pos_iff.mp hpos
      classical
      rw [hasCospectralMateViaQGamma_iff] at hHmate
      obtain ⟨X, _, _⟩ := hHmate
      have hm : m ≤ n := by simpa using Fintype.card_le_of_embedding X
      omega
    rw [h0, Nat.cast_zero]
    have h1 : (0 : ℝ) < (Nat.card Q.respectingVecs : ℝ) :=
      Nat.cast_pos.mpr (card_respectingVecs_pos Q)
    have h2 : (0 : ℝ) < (SimpleGraph.unlabeledGraphCount (n - m) : ℝ) :=
      Nat.cast_pos.mpr (SimpleGraph.unlabeledGraphCount_pos (n - m))
    positivity
  · have hm : m ≤ n := not_lt.mp hnm
    have hle : (qGammaMateCount Q Γ n : ℝ) ≤ (Nat.card (calT Q Γ n) : ℝ) :=
      Nat.cast_le.mpr (qGammaMateCount_le_card_calT Q Γ n)
    rwa [card_calT hm hΓ, Nat.cast_mul, Nat.cast_pow] at hle

/-! ### 3. Lemma 12 (`lem:uniqueext`): Unique Extension on a `(Q, Γ)`-Switching Tuple -/

/-- **Lemma 12 (`\label{lem:uniqueext}`)**: if `Q` is a `Q`-switching matrix, `X : Fin m ↪ W`,
`i₀ : Fin m`, and two graphs `G₁ G₂ : SimpleGraph W` agree on all pairs not containing `X i₀` and
both admit `X` as a `(Q, Γ)`-switching tuple, then `G₁ = G₂`. -/
theorem eq_of_hasQGammaSwitchingTuple_eq_outside {m : ℕ} {W : Type*}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : IsQSwitchingMatrix Q) {Γ : SimpleGraph (Fin m)}
    {X : Fin m ↪ W} (i₀ : Fin m) {G₁ G₂ : SimpleGraph W}
    (hout : ∀ u v, u ≠ X i₀ → v ≠ X i₀ → (G₁.Adj u v ↔ G₂.Adj u v))
    (h₁ : @SimpleGraph.HasQGammaSwitchingTuple (Fin m) W _ G₁ (Classical.decRel G₁.Adj) Q Γ X)
    (h₂ : @SimpleGraph.HasQGammaSwitchingTuple (Fin m) W _ G₂ (Classical.decRel G₂.Adj) Q Γ X) :
    G₁ = G₂ := by
  classical
  have hQ' : Qᵀ.HasNoIntegralCols :=
    (Matrix.hasNoIntegralCols_iff_transpose hQ.mem_orthogonalGroup).mp hQ.hasNoIntegralCols
  have hX_adj : ∀ j : Fin m, G₁.Adj (X i₀) (X j) ↔ G₂.Adj (X i₀) (X j) := fun j ↦ by
    have h1 : G₁.Adj (X i₀) (X j) ↔ Γ.Adj i₀ j := by
      change (G₁.comap X).Adj i₀ j ↔ Γ.Adj i₀ j; rw [h₁.1]
    have h2 : G₂.Adj (X i₀) (X j) ↔ Γ.Adj i₀ j := by
      change (G₂.comap X).Adj i₀ j ↔ Γ.Adj i₀ j; rw [h₂.1]
    exact h1.trans h2.symm
  have hw_adj : ∀ w : W, w ∉ Set.range X → (G₁.Adj (X i₀) w ↔ G₂.Adj (X i₀) w) := fun w hw ↦ by
    let v₁ : Fin m → ℝ := fun i ↦ if G₁.Adj (X i) w then 1 else 0
    let v₂ : Fin m → ℝ := fun i ↦ if G₂.Adj (X i) w then 1 else 0
    have hv₁ := h₁.2.2 w hw
    have hv₂ := h₂.2.2 w hw
    have heq_ne : ∀ i : Fin m, i ≠ i₀ → v₁ i = v₂ i := fun i hi ↦ by
      have hne₁ : X i ≠ X i₀ := X.injective.ne hi
      have hne₂ : w ≠ X i₀ := fun h ↦ hw ⟨i₀, h.symm⟩
      simp only [v₁, v₂, hout (X i) w hne₁ hne₂]
    have hsub : v₁ - v₂ = (v₁ i₀ - v₂ i₀) • Pi.single i₀ (1 : ℝ) := by
      ext i
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [hi, heq_ne i hi]
    have hmul : Qᵀ *ᵥ (v₁ - v₂) = (v₁ i₀ - v₂ i₀) • fun j ↦ Qᵀ j i₀ := by
      rw [hsub, Matrix.mulVec_smul]
      congr 1
      ext j
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    by_contra hne_adj
    have hv_diff : v₁ i₀ - v₂ i₀ = 1 ∨ v₁ i₀ - v₂ i₀ = -1 := by
      by_cases h1 : G₁.Adj (X i₀) w <;> by_cases h2 : G₂.Adj (X i₀) w <;>
        simp_all [v₁, v₂]
    refine hQ' i₀ fun j ↦ ?_
    have hj := congrFun hmul j
    rw [Matrix.mulVec_sub] at hj
    have hbin_int : ∀ x : ℝ, (x = 0 ∨ x = 1) → ∃ z : ℤ, x = (z : ℝ) := by
      rintro x (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    obtain ⟨z₁, hz₁⟩ := hbin_int _ (hv₁.2 j)
    obtain ⟨z₂, hz₂⟩ := hbin_int _ (hv₂.2 j)
    have hz₁' : (Qᵀ *ᵥ v₁) j = (z₁ : ℝ) := hz₁
    have hz₂' : (Qᵀ *ᵥ v₂) j = (z₂ : ℝ) := hz₂
    have hj_val : (Qᵀ *ᵥ v₁) j - (Qᵀ *ᵥ v₂) j = (v₁ i₀ - v₂ i₀) * Qᵀ j i₀ := by
      simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hj
    rcases hv_diff with hd | hd
    · refine ⟨z₁ - z₂, ?_⟩
      push_cast
      rw [hz₁', hz₂', hd, one_mul] at hj_val
      exact hj_val.symm
    · refine ⟨z₂ - z₁, ?_⟩
      push_cast
      rw [hz₁', hz₂', hd, neg_one_mul] at hj_val
      linarith
  ext u v
  by_cases hu : u = X i₀
  · subst hu
    by_cases hv : v ∈ Set.range X
    · obtain ⟨j, rfl⟩ := hv; exact hX_adj j
    · exact hw_adj v hv
  · by_cases hv : v = X i₀
    · subst hv
      rw [G₁.adj_comm, G₂.adj_comm]
      by_cases hu_mem : u ∈ Set.range X
      · obtain ⟨j, rfl⟩ := hu_mem; exact hX_adj j
      · exact hw_adj u hu_mem
    · exact hout u v hu hv

end Papers.arxiv_2503_08627

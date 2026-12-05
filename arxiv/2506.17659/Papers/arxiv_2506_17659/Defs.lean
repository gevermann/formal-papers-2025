module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lies Beers, Raffaella Mulas, "Coloring
   outside the lines: Spectral bounds for generalized hypergraph colorings", arXiv:2506.17659,
   https://arxiv.org/abs/2506.17659, DOI: https://doi.org/10.1016/j.laa.2026.02.026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.OrientedColoring
public import PaperLib.Combinatorics.Hypergraph.OrientedMatrix

/-!
# Shared Definitions: Color-Class Test Functions and $q$-Tailored Colorings

Shared test-function definitions (`def:gij`, `eq:g_ij`, `eq:gammaij`) and the paper's novel
$q$-tailored coloring invariants (`def:q-tailored1`) for Lies Beers and Raffaella Mulas,
*"Coloring outside the lines: Spectral bounds for generalized hypergraph colorings"*
(`arXiv:2506.17659`, `hypergraphs.tex`).

## Main declarations

- **Weighted cross-class sum and pair restriction (`eq:S_ij`, `eq:g_ij`, `eq:h_ij`, L450–509)**:
  `Papers.arxiv_2506_17659.crossAdjSum`, `Papers.arxiv_2506_17659.colorPairRestrict`.
- **Unweighted color-class difference indicator (`def:gij`, L603–612)**:
  `Papers.arxiv_2506_17659.colorDiffIndicator`,
  `Papers.arxiv_2506_17659.linearIndependent_colorDiffIndicator`.
- **Edge color-class difference indicator (`eq:gammaij`, L1257–1262)**:
  `Papers.arxiv_2506_17659.edgeColorDiffIndicator`,
  `Papers.arxiv_2506_17659.linearIndependent_edgeColorDiffIndicator`.
- **$q$-tailored vertex coloring (`def:q-tailored1`, L385–393)**:
  `Papers.arxiv_2506_17659.IsQTailoredColoring`,
  `Papers.arxiv_2506_17659.QTailoredColorable`,
  `Papers.arxiv_2506_17659.qTailoredChromNum`,
  `Papers.arxiv_2506_17659.exists_isQTailoredColoring_fin_qTailoredChromNum`,
  `Papers.arxiv_2506_17659.isDProperColoring_isQTailoredColoring`,
  `Papers.arxiv_2506_17659.qTailoredChromNum_le_dProperChromNum`,
  `Papers.arxiv_2506_17659.two_le_qTailoredChromNum`,
  `Papers.arxiv_2506_17659.qTailoredChromNum_sub_one_eq_one`.

## Source correspondence

Corresponds to `hypergraphs.tex`:
- `\label{def:q-tailored1}` and following remark (L385–395): `IsQTailoredColoring`,
  `QTailoredColorable`, `qTailoredChromNum`, `isDProperColoring_isQTailoredColoring`,
  `qTailoredChromNum_le_dProperChromNum`, `two_le_qTailoredChromNum`,
  `qTailoredChromNum_sub_one_eq_one`.
- `\label{eq:S_ij}` (L450–452): `crossAdjSum`.
- `\label{eq:g_ij}`, `\label{eq:h_ij}` (L460–466, L503–509): `colorPairRestrict`.
- `\label{def:gij}` (L603–612): `colorDiffIndicator`, `linearIndependent_colorDiffIndicator`.
- `\label{eq:gammaij}` (L1257–1262): `edgeColorDiffIndicator`,
  `linearIndependent_edgeColorDiffIndicator`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2506_17659

open OrientedHypergraph

section TestFunctions

/-- Cross-color-class weighted adjacency sum
`S_{i,j}^g = ∑_{v : c v = i} ∑_{w : c w = j} A_{v,w} g(v) g(w)`. -/
noncomputable def crossAdjSum {V α : Type*} [Fintype V] (Γ : OrientedHypergraph V)
    (c : V → α) (g : V → ℝ) (i j : α) : ℝ :=
  ∑ v : V, ∑ w : V,
    by classical exact if c v = i ∧ c w = j then Γ.adjMatrix v w * g v * g w else 0

lemma crossAdjSum_def {V α : Type*} [Fintype V] (Γ : OrientedHypergraph V)
    (c : V → α) (g : V → ℝ) (i j : α) :
    crossAdjSum Γ c g i j = ∑ v : V, ∑ w : V,
      by classical exact if c v = i ∧ c w = j then Γ.adjMatrix v w * g v * g w else 0 := by
  rfl

@[simp, grind =]
theorem crossAdjSum_eq {V α : Type*} [Fintype V] [DecidableEq α] (Γ : OrientedHypergraph V)
    (c : V → α) (g : V → ℝ) (i j : α) :
    crossAdjSum Γ c g i j =
      ∑ v : V, ∑ w : V, if c v = i ∧ c w = j then Γ.adjMatrix v w * g v * g w else 0 := by
  rw [crossAdjSum_def]; congr!

theorem crossAdjSum_comm {V α : Type*} [Fintype V] (Γ : OrientedHypergraph V)
    (c : V → α) (g : V → ℝ) (i j : α) :
    crossAdjSum Γ c g i j = crossAdjSum Γ c g j i := by
  classical
  rw [crossAdjSum_eq, crossAdjSum_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : c v = i ∧ c w = j
  · rcases h with ⟨hvi, hwj⟩
    simp only [hvi, hwj, and_self, ↓reduceIte, Γ.isSymm_adjMatrix.apply v w]
    ring
  · have h' : ¬ (c w = j ∧ c v = i) := fun ⟨hwj, hvi⟩ ↦ h ⟨hvi, hwj⟩
    simp [h, h']

/-- Signed restriction `g_{i,j}` of `g : V → ℝ` to color classes `(i, j)`: `g v` when `c v = i`,
`-g v` when `c v = j` (`c v ≠ i`), and `0` otherwise. -/
noncomputable def colorPairRestrict {V α : Type*} (c : V → α) (g : V → ℝ) (i j : α) (v : V) : ℝ :=
  by classical exact if c v = i then g v else if c v = j then -g v else 0

lemma colorPairRestrict_def {V α : Type*} (c : V → α) (g : V → ℝ) (i j : α) (v : V) :
    colorPairRestrict c g i j v =
      by classical exact if c v = i then g v else if c v = j then -g v else 0 := by
  rfl

@[simp, grind =]
theorem colorPairRestrict_apply {V α : Type*} [DecidableEq α] (c : V → α) (g : V → ℝ) (i j : α)
    (v : V) :
    colorPairRestrict c g i j v = if c v = i then g v else if c v = j then -g v else 0 := by
  rw [colorPairRestrict_def]; congr!

theorem colorPairRestrict_of_eq_left {V α : Type*} {c : V → α} {g : V → ℝ} {i : α} (j : α)
    {v : V} (hv : c v = i) : colorPairRestrict c g i j v = g v := by
  classical simp [colorPairRestrict_apply, hv]

theorem colorPairRestrict_of_eq_right {V α : Type*} {c : V → α} {g : V → ℝ} {i j : α}
    (hij : i ≠ j) {v : V} (hv : c v = j) : colorPairRestrict c g i j v = -g v := by
  classical simp [colorPairRestrict_apply, hv, hij.symm]

theorem colorPairRestrict_of_ne {V α : Type*} {c : V → α} {g : V → ℝ} {i j : α} {v : V}
    (hvi : c v ≠ i) (hvj : c v ≠ j) : colorPairRestrict c g i j v = 0 := by
  classical simp [colorPairRestrict_apply, hvi, hvj]

/-- Color-class difference indicator `g_{i,j} : V → ℝ`: `1` on color class `i`,
`-1` on color class `j` (`j ≠ i`), and `0` outside `V_i ∪ V_j`. -/
noncomputable def colorDiffIndicator {V α : Type*} (c : V → α) (i j : α) (v : V) : ℝ :=
  colorPairRestrict c 1 i j v

lemma colorDiffIndicator_def {V α : Type*} (c : V → α) (i j : α) :
    colorDiffIndicator c i j = colorPairRestrict c 1 i j := by
  rfl

@[simp, grind =]
theorem colorDiffIndicator_apply {V α : Type*} [DecidableEq α] (c : V → α) (i j : α) (v : V) :
    colorDiffIndicator c i j v = if c v = i then 1 else if c v = j then -1 else 0 := by
  rw [colorDiffIndicator_def]; simp

theorem colorDiffIndicator_of_eq_left {V α : Type*} {c : V → α} {i : α} (j : α) {v : V}
    (hv : c v = i) : colorDiffIndicator c i j v = 1 := by
  rw [colorDiffIndicator_def]; exact colorPairRestrict_of_eq_left j hv

theorem colorDiffIndicator_of_eq_right {V α : Type*} {c : V → α} {i j : α} (hij : i ≠ j) {v : V}
    (hv : c v = j) : colorDiffIndicator c i j v = -1 := by
  rw [colorDiffIndicator_def]
  simpa using colorPairRestrict_of_eq_right (g := 1) hij hv

theorem colorDiffIndicator_of_ne {V α : Type*} {c : V → α} {i j : α} {v : V}
    (hvi : c v ≠ i) (hvj : c v ≠ j) : colorDiffIndicator c i j v = 0 := by
  rw [colorDiffIndicator_def]; exact colorPairRestrict_of_ne hvi hvj

/-- If every color class in `{j : α // j ≠ i₀}` has a vertex `c v_j = j.1` with `g v_j ≠ 0`,
the family `j ↦ colorPairRestrict c g i₀ j.1` is linearly independent over `ℝ`. -/
theorem linearIndependent_colorPairRestrict {V α : Type*} (c : V → α) (g : V → ℝ) (i₀ : α)
    (hwit : ∀ j : {j : α // j ≠ i₀}, ∃ v : V, c v = j.1 ∧ g v ≠ 0) :
    LinearIndependent ℝ (fun j : {j : α // j ≠ i₀} ↦ colorPairRestrict c g i₀ j.1) := by
  classical
  refine linearIndependent_iff'.mpr fun s a hsum j hj ↦ ?_
  obtain ⟨vj, hcvj, hgvj⟩ := hwit j
  have heval := congrFun hsum vj
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hsingle : (∑ k ∈ s, a k * colorPairRestrict c g i₀ k.1 vj) = a j * (-g vj) := by
    rw [Finset.sum_eq_single j]
    · rw [colorPairRestrict_of_eq_right j.2.symm hcvj]
    · intro k _ hkj
      have h1 : c vj ≠ i₀ := hcvj ▸ j.2
      have h2 : c vj ≠ k.1 := fun hck ↦ hkj (Subtype.ext (hck.symm.trans hcvj))
      rw [colorPairRestrict_of_ne h1 h2, mul_zero]
    · exact fun hnot ↦ absurd hj hnot
  rw [hsingle, mul_eq_zero] at heval
  exact heval.resolve_right (neg_ne_zero.mpr hgvj)

/-- For any surjective coloring `c : V → α` and base color `i₀ : α`, the `|α| - 1` indicator
functions `j ↦ colorDiffIndicator c i₀ j.1` (`j ≠ i₀`) are linearly independent over `ℝ`. -/
theorem linearIndependent_colorDiffIndicator {V α : Type*} {c : V → α}
    (hsurj : Function.Surjective c) (i₀ : α) :
    LinearIndependent ℝ (fun j : {j : α // j ≠ i₀} ↦ colorDiffIndicator c i₀ j.1) := by
  simp_rw [colorDiffIndicator_def]
  exact linearIndependent_colorPairRestrict c 1 i₀ fun j ↦
    let ⟨v, hv⟩ := hsurj j.1
    ⟨v, hv, one_ne_zero⟩

/-- Edge color-class difference indicator `γ_{i,j} : Γ.Edge → ℝ`: `1` on
active edges of color `i`, `-1` on active edges of color `j` (`j ≠ i`), and `0` otherwise. -/
noncomputable def edgeColorDiffIndicator {V α : Type*} [Fintype V] (Γ : OrientedHypergraph V)
    (c' : Set V → α) (i j : α) (e : Γ.Edge) : ℝ :=
  colorDiffIndicator (fun d : Γ.Edge ↦ c' (d.1 : Set V)) i j e

lemma edgeColorDiffIndicator_def {V α : Type*} [Fintype V] (Γ : OrientedHypergraph V)
    (c' : Set V → α) (i j : α) :
    edgeColorDiffIndicator Γ c' i j =
      colorDiffIndicator (fun d : Γ.Edge ↦ c' (d.1 : Set V)) i j := by
  rfl

@[simp, grind =]
theorem edgeColorDiffIndicator_apply {V α : Type*} [Fintype V] [DecidableEq α]
    (Γ : OrientedHypergraph V) (c' : Set V → α) (i j : α) (e : Γ.Edge) :
    edgeColorDiffIndicator Γ c' i j e =
      if c' (e.1 : Set V) = i then 1 else if c' (e.1 : Set V) = j then -1 else 0 := by
  rw [edgeColorDiffIndicator_def]; simp

/-- If every color in `α` is attained on `Γ.edges`, then for any `i₀ : α`, the family
`j ↦ edgeColorDiffIndicator Γ c' i₀ j.1` (`j ≠ i₀`) is linearly independent over `ℝ`. -/
theorem linearIndependent_edgeColorDiffIndicator {V α : Type*} [Fintype V]
    (Γ : OrientedHypergraph V) {c' : Set V → α}
    (hsurj : ∀ a : α, ∃ e ∈ Γ.edges, c' e = a) (i₀ : α) :
    LinearIndependent ℝ
      (fun j : {j : α // j ≠ i₀} ↦ edgeColorDiffIndicator Γ c' i₀ j.1) := by
  simp_rw [edgeColorDiffIndicator_def]
  refine linearIndependent_colorDiffIndicator (fun a ↦ ?_) i₀
  obtain ⟨e, he, hce⟩ := hsurj a
  exact ⟨⟨(Set.toFinite e).toFinset, mem_edgeFinset.mpr (by simpa using he)⟩, by simpa using hce⟩

end TestFunctions

/-! ### $q$-Tailored Vertex Coloring (`def:q-tailored1`) -/

section QTailoredColoring

private lemma sInf_natCast_eq_natCast_sInf {S : Set ℕ} (hne : S.Nonempty) :
    sInf ((Nat.cast : ℕ → ℕ∞) '' S) = ((sInf S : ℕ) : ℕ∞) := by
  refine le_antisymm (sInf_le (Set.mem_image_of_mem Nat.cast (Nat.sInf_mem hne))) ?_
  simp only [le_sInf_iff, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Nat.cast_le]
  exact fun _ hk ↦ Nat.sInf_le hk

private lemma sInf_natCast_ne_top_iff {S : Set ℕ} :
    sInf ((Nat.cast : ℕ → ℕ∞) '' S) ≠ ⊤ ↔ S.Nonempty := by
  refine ⟨fun hne ↦ ?_, fun ⟨k, hk⟩ ↦
    ((sInf_le (Set.mem_image_of_mem Nat.cast hk)).trans_lt (ENat.natCast_lt_top k)).ne⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.image_empty, sInf_empty] at hne
  exact hne rfl

private lemma sInf_natCast_le_iff {S : Set ℕ} (hmono : ∀ ⦃a b⦄, a ≤ b → a ∈ S → b ∈ S)
    {k : ℕ} : sInf ((Nat.cast : ℕ → ℕ∞) '' S) ≤ k ↔ k ∈ S := by
  refine ⟨fun hle ↦ ?_, fun hk ↦ sInf_le (Set.mem_image_of_mem Nat.cast hk)⟩
  have hne : S.Nonempty := sInf_natCast_ne_top_iff.mp (hle.trans_lt (ENat.natCast_lt_top k)).ne
  rw [sInf_natCast_eq_natCast_sInf hne, Nat.cast_le] at hle
  exact hmono hle (Nat.sInf_mem hne)

private lemma sInf_natCast_toNat_mem {S : Set ℕ}
    (hne : sInf ((Nat.cast : ℕ → ℕ∞) '' S) ≠ ⊤) :
    (sInf ((Nat.cast : ℕ → ℕ∞) '' S)).toNat ∈ S := by
  have hS := sInf_natCast_ne_top_iff.mp hne
  rw [sInf_natCast_eq_natCast_sInf hS, ENat.toNat_natCast]
  exact Nat.sInf_mem hS

private lemma sInf_natCast_pos_of_zero_notMem {S : Set ℕ} (h0 : 0 ∉ S) :
    0 < sInf ((Nat.cast : ℕ → ℕ∞) '' S) := by
  rw [pos_iff_ne_zero]; intro heq
  have hle : sInf ((Nat.cast : ℕ → ℕ∞) '' S) ≤ ((0 : ℕ) : ℕ∞) := heq.le
  have hne : S.Nonempty := sInf_natCast_ne_top_iff.mp (hle.trans_lt (ENat.natCast_lt_top 0)).ne
  rw [sInf_natCast_eq_natCast_sInf hne, Nat.cast_le, Nat.le_zero] at hle
  exact h0 (hle ▸ Nat.sInf_mem hne)

private lemma fin_ne_equiv_pred {m : ℕ} (i₀ : Fin (m + 1)) :
    Nonempty ({i : Fin (m + 1) // i ≠ i₀} ≃ Fin m) := by
  classical
  refine ⟨Fintype.equivFinOfCardEq ?_⟩
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega

private lemma exists_surjective_fin_recolor {V : Type*} {P : ∀ k : ℕ, (V → Fin k) → Prop}
    (hdrop : ∀ {m : ℕ} (c : V → Fin (m + 1)), P (m + 1) c →
      ∀ (i₀ : Fin (m + 1)) (f : {i : Fin (m + 1) // i ≠ i₀} → Fin m),
        Function.Injective f → (∀ v, c v ≠ i₀) → ∃ c' : V → Fin m, P m c')
    (k : ℕ) (hk : ∃ c : V → Fin k, P k c)
    (hmin : ∀ m < k, ¬ ∃ c : V → Fin m, P m c) :
    ∃ c : V → Fin k, P k c ∧ Function.Surjective c := by
  obtain ⟨c, hc⟩ := hk
  refine ⟨c, hc, fun i₀ ↦ ?_⟩
  by_contra hmiss; push Not at hmiss
  cases k with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    obtain ⟨f⟩ := fin_ne_equiv_pred i₀
    obtain ⟨c', hc'⟩ := hdrop c hc i₀ f f.injective hmiss
    exact hmin m (Nat.lt_succ_self m) ⟨c', hc'⟩

variable {V α β : Type*} [Fintype V]

/-- A vertex map `c : V → α` is a *`q`-tailored coloring* of `Γ` if
every vertex `v : V` satisfies `∑_{w : c w = c v} |Γ.pairAdjCoeff v w| ≤ q * Γ.degree v`. -/
def IsQTailoredColoring (Γ : OrientedHypergraph V) (q : ℝ) (c : V → α) : Prop :=
  ∀ v : V, (∑ w : V, by classical exact if c w = c v then (|Γ.pairAdjCoeff v w| : ℝ) else 0) ≤
    q * (Γ.degree v : ℝ)

lemma isQTailoredColoring_def (Γ : OrientedHypergraph V) (q : ℝ) (c : V → α) :
    IsQTailoredColoring Γ q c ↔
      ∀ v : V,
        (∑ w : V, by classical exact if c w = c v then (|Γ.pairAdjCoeff v w| : ℝ) else 0) ≤
          q * (Γ.degree v : ℝ) := by
  rfl

@[simp, grind =]
theorem isQTailoredColoring_iff [DecidableEq α] {Γ : OrientedHypergraph V} {q : ℝ}
    {c : V → α} :
    IsQTailoredColoring Γ q c ↔
      ∀ v : V, (∑ w : V, if c w = c v then (|Γ.pairAdjCoeff v w| : ℝ) else 0) ≤
        q * (Γ.degree v : ℝ) := by
  simp only [isQTailoredColoring_def]; congr!

theorem bot_isQTailoredColoring (q : ℝ) (c : V → α) :
    IsQTailoredColoring (⊥ : OrientedHypergraph V) q c := by
  classical
  rw [isQTailoredColoring_iff]
  intro v
  have hzero : ∀ w : V, (⊥ : OrientedHypergraph V).pairAdjCoeff v w = 0 := fun w ↦ by
    by_cases hvw : v = w
    · subst hvw; simp
    · rw [pairAdjCoeff_of_ne hvw, pairAntiorientedCount_def, pairCoorientedCount_def]
      have hemp : (⊥ : OrientedHypergraph V).edgeFinset = ∅ := by ext s; simp
      simp
  simp [hzero]

/-- Increasing `q` (`q₁ ≤ q₂`) preserves `q`-tailored colorings. -/
theorem IsQTailoredColoring.mono {Γ : OrientedHypergraph V} {q₁ q₂ : ℝ} {c : V → α}
    (hq : q₁ ≤ q₂) (hc : IsQTailoredColoring Γ q₁ c) : IsQTailoredColoring Γ q₂ c := by
  rw [isQTailoredColoring_def] at hc ⊢
  exact fun v ↦ (hc v).trans (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _))

theorem IsQTailoredColoring.comp_of_injective {Γ : OrientedHypergraph V} {q : ℝ} {c : V → α}
    (hc : IsQTailoredColoring Γ q c) {f : α → β} (hf : Function.Injective f) :
    IsQTailoredColoring Γ q (f ∘ c) := by
  classical
  rw [isQTailoredColoring_def] at hc ⊢
  intro v; simpa only [Function.comp_apply, hf.eq_iff] using hc v

theorem negOrient_isQTailoredColoring_iff (Γ : OrientedHypergraph V) (q : ℝ) (c : V → α) :
    IsQTailoredColoring Γ.negOrient q c ↔ IsQTailoredColoring Γ q c := by
  simp only [isQTailoredColoring_def, pairAdjCoeff_negOrient, negOrient_degree]

/-- `Γ` is *`q`-tailored `k`-colorable* if it admits a `q`-tailored coloring into `Fin k`. -/
def QTailoredColorable (Γ : OrientedHypergraph V) (q : ℝ) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, IsQTailoredColoring Γ q c

lemma qTailoredColorable_def (Γ : OrientedHypergraph V) (q : ℝ) (k : ℕ) :
    QTailoredColorable Γ q k ↔ ∃ c : V → Fin k, IsQTailoredColoring Γ q c := by
  rfl

@[grind =]
theorem qTailoredColorable_iff (Γ : OrientedHypergraph V) (q : ℝ) (k : ℕ) :
    QTailoredColorable Γ q k ↔ ∃ c : V → Fin k, IsQTailoredColoring Γ q c := by
  rfl

theorem QTailoredColorable.mono {Γ : OrientedHypergraph V} {q : ℝ} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : QTailoredColorable Γ q k₁) : QTailoredColorable Γ q k₂ := by
  rw [qTailoredColorable_def] at h ⊢
  obtain ⟨c, hc⟩ := h
  exact ⟨Fin.castLE hle ∘ c, hc.comp_of_injective (Fin.castLE_injective hle)⟩

theorem QTailoredColorable.mono_q {Γ : OrientedHypergraph V} {q₁ q₂ : ℝ} {k : ℕ} (hq : q₁ ≤ q₂)
    (h : QTailoredColorable Γ q₁ k) : QTailoredColorable Γ q₂ k := by
  rw [qTailoredColorable_def] at h ⊢
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono hq⟩

@[simp]
theorem qTailoredColorable_zero_iff (Γ : OrientedHypergraph V) (q : ℝ) :
    QTailoredColorable Γ q 0 ↔ IsEmpty V := by
  rw [qTailoredColorable_def]
  exact ⟨fun ⟨c, _⟩ ↦ ⟨fun v ↦ (c v).elim0⟩,
    fun _ ↦ ⟨isEmptyElim, by rw [isQTailoredColoring_def]; intro v; exact isEmptyElim v⟩⟩

/-- For `0 ≤ q`, `Γ` is `q`-tailored `(Fintype.card V)`-colorable. -/
theorem qTailoredColorable_card (Γ : OrientedHypergraph V) {q : ℝ} (hq : 0 ≤ q) :
    QTailoredColorable Γ q (Fintype.card V) := by
  rw [qTailoredColorable_def]
  refine ⟨Fintype.equivFin V, ?_⟩
  rw [isQTailoredColoring_iff]
  intro v
  have hsum : (∑ w : V, if (Fintype.equivFin V) w = (Fintype.equivFin V) v
      then (|Γ.pairAdjCoeff v w| : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    split_ifs with h
    · have hwv : w = v := (Fintype.equivFin V).injective h; subst hwv; simp
    · rfl
  rw [hsum]; exact mul_nonneg hq (Nat.cast_nonneg _)

/-- The *`q`-tailored chromatic number* `qTailoredChromNum Γ q : ℕ∞` of `Γ`. -/
noncomputable def qTailoredChromNum (Γ : OrientedHypergraph V) (q : ℝ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | QTailoredColorable Γ q k})

lemma qTailoredChromNum_def (Γ : OrientedHypergraph V) (q : ℝ) :
    qTailoredChromNum Γ q = sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | QTailoredColorable Γ q k}) := by
  rfl

theorem QTailoredColorable.qTailoredChromNum_le {Γ : OrientedHypergraph V} {q : ℝ} {k : ℕ}
    (h : QTailoredColorable Γ q k) : qTailoredChromNum Γ q ≤ k := by
  rw [qTailoredChromNum_def]
  exact sInf_le (Set.mem_image_of_mem Nat.cast h)

/-- `qTailoredChromNum Γ q ≤ k` if and only if `QTailoredColorable Γ q k`. -/
theorem qTailoredChromNum_le_iff_qTailoredColorable (Γ : OrientedHypergraph V) (q : ℝ) (k : ℕ) :
    qTailoredChromNum Γ q ≤ k ↔ QTailoredColorable Γ q k := by
  rw [qTailoredChromNum_def]
  exact sInf_natCast_le_iff fun _ _ hle h ↦ QTailoredColorable.mono hle h

/-- `qTailoredChromNum Γ q` is antitone in `q`. -/
theorem qTailoredChromNum_antitone (Γ : OrientedHypergraph V) {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) :
    qTailoredChromNum Γ q₂ ≤ qTailoredChromNum Γ q₁ := by
  simp only [qTailoredChromNum_def, le_sInf_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact fun _ hk ↦ (hk.mono_q hq).qTailoredChromNum_le

/-- Whenever `0 ≤ q`, `qTailoredChromNum Γ q ≠ ⊤`. -/
theorem qTailoredChromNum_ne_top_of_fintype (Γ : OrientedHypergraph V) {q : ℝ} (hq : 0 ≤ q) :
    qTailoredChromNum Γ q ≠ ⊤ :=
  ((qTailoredColorable_card Γ hq).qTailoredChromNum_le.trans_lt (ENat.natCast_lt_top _)).ne

/-- When `V` is nonempty, `0 < qTailoredChromNum Γ q`. -/
theorem qTailoredChromNum_pos_of_nonempty [Nonempty V] (Γ : OrientedHypergraph V) (q : ℝ) :
    0 < qTailoredChromNum Γ q := by
  rw [qTailoredChromNum_def]
  exact sInf_natCast_pos_of_zero_notMem (by simp [not_isEmpty_of_nonempty])

/-- Whenever `qTailoredChromNum Γ q ≠ ⊤`, there exists a surjective `q`-tailored coloring of `Γ`
with `(qTailoredChromNum Γ q).toNat` colors. -/
theorem exists_isQTailoredColoring_fin_qTailoredChromNum_of_ne_top {Γ : OrientedHypergraph V}
    {q : ℝ} (hfin : qTailoredChromNum Γ q ≠ ⊤) :
    ∃ c : V → Fin (qTailoredChromNum Γ q).toNat,
      IsQTailoredColoring Γ q c ∧ Function.Surjective c := by
  have hk : QTailoredColorable Γ q (qTailoredChromNum Γ q).toNat := by
    rw [qTailoredChromNum_def] at hfin ⊢
    exact sInf_natCast_toNat_mem hfin
  rw [qTailoredColorable_def] at hk
  refine exists_surjective_fin_recolor (P := fun _ c ↦ IsQTailoredColoring Γ q c)
    (fun c hc _ f hfinj hmiss ↦ ⟨fun v ↦ f ⟨c v, hmiss v⟩, ?_⟩) _ hk fun m hm hcm ↦ ?_
  · rw [isQTailoredColoring_def] at hc ⊢
    intro v; convert hc v using 2; simp [hfinj.eq_iff, Subtype.ext_iff]
  · have hle : qTailoredChromNum Γ q ≤ m :=
      QTailoredColorable.qTailoredChromNum_le ((qTailoredColorable_def Γ q m).mpr hcm)
    rw [← ENat.natCast_toNat hfin, Nat.cast_le] at hle
    exact Nat.not_lt_of_ge hle hm

/-- Whenever `0 ≤ q`, there exists a surjective `q`-tailored coloring of `Γ` with
`(qTailoredChromNum Γ q).toNat` colors. -/
theorem exists_isQTailoredColoring_fin_qTailoredChromNum (Γ : OrientedHypergraph V) {q : ℝ}
    (hq : 0 ≤ q) :
    ∃ c : V → Fin (qTailoredChromNum Γ q).toNat,
      IsQTailoredColoring Γ q c ∧ Function.Surjective c :=
  exists_isQTailoredColoring_fin_qTailoredChromNum_of_ne_top
    (qTailoredChromNum_ne_top_of_fintype Γ hq)

private lemma sum_natAbs_pairAdjCoeff_eq_sum_incEdgeFinset [DecidableEq V]
    {Γ : OrientedHypergraph V} (hu : Γ.IsUnoriented) (P : V → Prop) [DecidablePred P] (v : V) :
    (∑ w : V, if P w then (Γ.pairAdjCoeff v w).natAbs else 0) =
      ∑ e ∈ Γ.incEdgeFinset v, #((e.erase v).filter P) := by
  have hterm : ∀ w : V,
      (if P w then (Γ.pairAdjCoeff v w).natAbs else 0) =
        ∑ e ∈ Γ.incEdgeFinset v, if w ∈ e ∧ w ≠ v ∧ P w then 1 else 0 := fun w ↦ by
    by_cases hwv : w = v
    · subst hwv; simp
    · have hadj : (Γ.pairAdjCoeff v w).natAbs = #(Γ.edgeFinset.filter fun e ↦ v ∈ e ∧ w ∈ e) := by
        rw [hu.pairAdjCoeff_eq_neg_card_filter (Ne.symm hwv), Int.natAbs_neg, Int.natAbs_natCast]
      have hcard : #(Γ.edgeFinset.filter fun e ↦ v ∈ e ∧ w ∈ e) =
          ∑ e ∈ Γ.incEdgeFinset v, if w ∈ e then 1 else 0 := by
        rw [Finset.card_filter, incEdgeFinset_def, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hv : v ∈ e <;> by_cases hw : w ∈ e <;> simp [hv, hw]
      by_cases hPw : P w <;> simp [hadj, hcard, hPw, hwv]
  rw [Finset.sum_congr rfl fun w _ ↦ hterm w, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hfilt : (e.erase v).filter P = Finset.univ.filter fun w ↦ w ∈ e ∧ w ≠ v ∧ P w := by
    ext w; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
  rw [hfilt, Finset.card_filter]

private lemma sum_abs_pairAdjCoeff_eq_cast_sum_incEdgeFinset [DecidableEq V]
    {Γ : OrientedHypergraph V} (hu : Γ.IsUnoriented) (P : V → Prop) [DecidablePred P] (v : V) :
    (∑ w : V, if P w then (|Γ.pairAdjCoeff v w| : ℝ) else 0) =
      ((∑ e ∈ Γ.incEdgeFinset v, #((e.erase v).filter P) : ℕ) : ℝ) := by
  rw [← sum_natAbs_pairAdjCoeff_eq_sum_incEdgeFinset hu P v, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs
  · rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  · simp

/-- Every `d`-proper coloring (`1 ≤ d`) of an unoriented hypergraph is `((d : ℝ) - 1)`-tailored
(Section 2.2 remark following `\label{def:q-tailored1}`, L393). -/
theorem isDProperColoring_isQTailoredColoring {Γ : OrientedHypergraph V} (hu : Γ.IsUnoriented)
    {d : ℕ} (hd : 1 ≤ d) {c : V → α} (hc : Γ.IsDProperColoring d c) :
    IsQTailoredColoring Γ ((d : ℝ) - 1) c := by
  classical
  rw [isQTailoredColoring_iff]
  intro v
  rw [sum_abs_pairAdjCoeff_eq_cast_sum_incEdgeFinset hu (fun w ↦ c w = c v) v]
  have hle : ∀ e ∈ Γ.incEdgeFinset v, #((e.erase v).filter fun w ↦ c w = c v) ≤ d - 1 := by
    intro e he
    obtain ⟨heE, hve⟩ := mem_incEdgeFinset.mp he
    have hsub : ((e.filter fun w ↦ c w = c v : Finset V) : Set V) = (e : Set V) ∩ c ⁻¹' {c v} := by
      ext w; simp
    have hcard : #(e.filter fun w ↦ c w = c v) ≤ d := by
      rw [← Set.ncard_coe_finset, hsub]; exact (hc (e : Set V) heE (c v)).2
    have hsub_er : (e.erase v).filter (fun w ↦ c w = c v) ⊆
        (e.filter fun w ↦ c w = c v).erase v := fun w hw ↦ by
      rw [Finset.mem_filter, Finset.mem_erase] at hw
      exact Finset.mem_erase.mpr ⟨hw.1.1, Finset.mem_filter.mpr ⟨hw.1.2, hw.2⟩⟩
    have hmem : v ∈ e.filter fun w ↦ c w = c v := Finset.mem_filter.mpr ⟨hve, rfl⟩
    have hcard_er := (Finset.card_le_card hsub_er).trans_eq (Finset.card_erase_of_mem hmem)
    omega
  have hnat : (∑ e ∈ Γ.incEdgeFinset v, #((e.erase v).filter fun w ↦ c w = c v)) ≤
      (d - 1) * Γ.degree v := by
    calc (∑ e ∈ Γ.incEdgeFinset v, #((e.erase v).filter fun w ↦ c w = c v))
        ≤ ∑ _e ∈ Γ.incEdgeFinset v, (d - 1) := Finset.sum_le_sum hle
      _ = (d - 1) * Γ.degree v := by
            rw [Finset.sum_const, smul_eq_mul, Γ.card_incEdgeFinset v, mul_comm]
  have hreal : ((∑ e ∈ Γ.incEdgeFinset v, #((e.erase v).filter fun w ↦ c w = c v) : ℕ) : ℝ) ≤
      (((d - 1 : ℕ) : ℝ)) * (Γ.degree v : ℝ) := by exact_mod_cast hnat
  rwa [Nat.cast_sub hd, Nat.cast_one] at hreal

/-- For an unoriented hypergraph `Γ` on `[Fintype V]` and `1 ≤ d`,
`qTailoredChromNum Γ ((d : ℝ) - 1) ≤ Γ.dProperChromNum d`. -/
theorem qTailoredChromNum_le_dProperChromNum (Γ : OrientedHypergraph V) (hu : Γ.IsUnoriented)
    {d : ℕ} (hd : 1 ≤ d) : qTailoredChromNum Γ ((d : ℝ) - 1) ≤ Γ.dProperChromNum d := by
  simp only [dProperChromNum_def, le_sInf_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  rintro k ⟨c, hc⟩
  exact QTailoredColorable.qTailoredChromNum_le
    ((qTailoredColorable_def Γ ((d : ℝ) - 1) k).mpr
      ⟨c, isDProperColoring_isQTailoredColoring hu hd hc⟩)

/-- In `ℕ∞`, if an unoriented `c`-uniform hypergraph has a vertex of positive degree and
`q < (c : ℝ) - 1`, then `(2 : ℕ∞) ≤ qTailoredChromNum Γ q`. -/
theorem two_le_qTailoredChromNum_enat {Γ : OrientedHypergraph V} {c : ℕ} (hu : Γ.IsUnoriented)
    (hunif : Γ.IsUniform c) (hdeg : ∃ v, 0 < Γ.degree v) {q : ℝ} (hq : q < (c : ℝ) - 1) :
    (2 : ℕ∞) ≤ qTailoredChromNum Γ q := by
  classical
  simp only [qTailoredChromNum_def, qTailoredColorable_def, le_sInf_iff, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rintro k ⟨col, hcol⟩; obtain ⟨v, hv⟩ := hdeg
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Nat.cast_le]
  by_contra hlt
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact Fin.elim0 (col v)
  · have hsame : ∀ w : V, col w = col v := fun _ ↦ Subsingleton.elim _ _
    have hid := sum_abs_pairAdjCoeff_eq_cast_sum_incEdgeFinset hu (fun w ↦ col w = col v) v
    have hterm : ∀ e ∈ Γ.incEdgeFinset v,
        (#((e.erase v).filter fun w ↦ col w = col v) : ℝ) = (c : ℝ) - 1 := fun e he ↦ by
      obtain ⟨heE, hve⟩ := mem_incEdgeFinset.mp he
      have hec : #e = c := hunif.card_eq_of_mem_edgeFinset (mem_edgeFinset.mpr heE)
      have hcpos : 1 ≤ c := by rw [← hec]; exact Finset.card_pos.mpr ⟨v, hve⟩
      have hfilt : (e.erase v).filter (fun w ↦ col w = col v) = e.erase v := by
        ext w; simp [hsame w]
      rw [hfilt, Finset.card_erase_of_mem hve, hec, Nat.cast_sub hcpos, Nat.cast_one]
    rw [isQTailoredColoring_iff] at hcol
    have hle := hcol v
    rw [hid, Nat.cast_sum, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      Γ.card_incEdgeFinset v, mul_comm] at hle
    exact absurd (le_of_mul_le_mul_right hle (Nat.cast_pos.mpr hv)) (not_le_of_gt hq)

/-- If an unoriented `c`-uniform hypergraph has a vertex of positive degree and
`0 ≤ q < (c : ℝ) - 1`, then `2 ≤ (qTailoredChromNum Γ q).toNat`. -/
theorem two_le_qTailoredChromNum {Γ : OrientedHypergraph V} {c : ℕ} (hu : Γ.IsUnoriented)
    (hunif : Γ.IsUniform c) (hdeg : ∃ v, 0 < Γ.degree v) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q < (c : ℝ) - 1) : 2 ≤ (qTailoredChromNum Γ q).toNat := by
  have hle := two_le_qTailoredChromNum_enat hu hunif hdeg hq
  rw [← ENat.natCast_toNat (qTailoredChromNum_ne_top_of_fintype Γ hq0)] at hle
  exact Nat.cast_le.mp hle

/-- Every nonempty unoriented `c`-uniform hypergraph (`1 ≤ c`) on `[Fintype V]` satisfies
`qTailoredChromNum Γ ((c : ℝ) - 1) = 1`. -/
theorem qTailoredChromNum_sub_one_eq_one [Nonempty V] {Γ : OrientedHypergraph V} {c : ℕ}
    (hu : Γ.IsUnoriented) (hunif : Γ.IsUniform c) (hc : 1 ≤ c) :
    qTailoredChromNum Γ ((c : ℝ) - 1) = 1 := by
  classical
  refine le_antisymm ?_ (Order.one_le_iff_pos.mpr (qTailoredChromNum_pos_of_nonempty Γ _))
  rw [← Nat.cast_one (R := ℕ∞), qTailoredChromNum_le_iff_qTailoredColorable, qTailoredColorable_def]
  refine ⟨fun _ ↦ 0, ?_⟩
  rw [isQTailoredColoring_iff]
  intro v
  have hid := sum_abs_pairAdjCoeff_eq_cast_sum_incEdgeFinset hu
    (fun w ↦ (0 : Fin 1) = (fun _ : V ↦ (0 : Fin 1)) v) v
  have hterm : ∀ e ∈ Γ.incEdgeFinset v,
      (#((e.erase v).filter fun w ↦ (0 : Fin 1) = (fun _ : V ↦ (0 : Fin 1)) v) : ℝ) =
        (c : ℝ) - 1 := fun e he ↦ by
    obtain ⟨heE, hve⟩ := mem_incEdgeFinset.mp he
    have hec : #e = c := hunif.card_eq_of_mem_edgeFinset (mem_edgeFinset.mpr heE)
    have hfilt : (e.erase v).filter (fun _ ↦ (0 : Fin 1) = (0 : Fin 1)) = e.erase v := by
      ext w; simp
    dsimp only; rw [hfilt, Finset.card_erase_of_mem hve, hec, Nat.cast_sub hc, Nat.cast_one]
  dsimp only at hid ⊢
  rw [hid, Nat.cast_sum, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    Γ.card_incEdgeFinset v, mul_comm]

end QTailoredColoring

end Papers.arxiv_2506_17659

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manju S Nair, Aparna Lakshmanan S, S
   Arumugam, "The k-Sudoku Number of Graphs", arXiv:2505.04920,
   https://arxiv.org/abs/2505.04920v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SudokuColoring.KSudoku

import PaperLib.Combinatorics.CactusGraph.Attach
import PaperLib.Combinatorics.FailedZeroForcing.Products
import Papers.arxiv_2505_04920.MaxDegree

/-!
# Induced Supergraph Triple Realizing `(k + 1)`-Sudoku as Chromatic Sudoku Number

Formalization under standard Lean axioms of Theorem 3.8 of Manju S Nair, Aparna Lakshmanan S., and
S Arumugam, *The $k$-Sudoku Number of Graphs* (`arXiv:2505.04920v1`,
`k-sudoku_number.tex`, lines 389--396): for every finite connected
simple graph $G_1$ with $\chi(G_1) = k$, there exist finite connected graphs $G_2$ and $G_3$ and
coherent induced-subgraph embeddings $e_{12} : G_1 \hookrightarrow_g G_2$,
$e_{23} : G_2 \hookrightarrow_g G_3$, and $e_{13} = e_{12}.\mathrm{trans}\;e_{23}$ such that
$\chi(G_2) = k$, $\chi(G_3) = k + 1$, and $\mathrm{sn}(G_3) = \mathrm{sn}(G_2, k + 1)$.

## Main declarations

- `exists_induced_supergraph_triple`: constructs connected induced supergraphs `G₂` and `G₃` for
  any finite connected `G₁` with `G₁.chromaticNumber = k` (`G₁.corona (⊥ : SimpleGraph (Fin k))`
  and apex-joined `G₃` when `2 ≤ k`, and `G₁` with `K₂` when `k = 1`).

## Source correspondence

Corresponds to Section 3 of `k-sudoku_number.tex`
(`arXiv:2505.04920v1`, Theorem 3.8, lines 389--396):
- `exists_induced_supergraph_triple` (covering both `k ≥ 2` and the `k = 1` boundary case).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2505_04920

open SimpleGraph

section InducedSupergraphTriple

private lemma surjective_of_coloring_chromaticNumber_eq {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) (hχ : G.chromaticNumber = k) (c : G.Coloring (Fin k)) :
    Function.Surjective c := by
  intro a
  by_contra hnone
  push Not at hnone
  let f : {b : Fin k // b ≠ a} → Fin (k - 1) := fun b ↦
    if hlt : b.1.1 < a.1 then ⟨b.1.1, by omega⟩ else ⟨b.1.1 - 1, by
      have hne : b.1.1 ≠ a.1 := fun hv ↦ b.2 (Fin.ext hv)
      omega⟩
  have hfinj : Function.Injective f := fun b₁ b₂ heq ↦ by
    have h1 : b₁.1.1 ≠ a.1 := fun hv ↦ b₁.2 (Fin.ext hv)
    have h2 : b₂.1.1 ≠ a.1 := fun hv ↦ b₂.2 (Fin.ext hv)
    by_cases hl1 : b₁.1.1 < a.1 <;> by_cases hl2 : b₂.1.1 < a.1 <;>
      simp only [f, hl1, hl2, ↓reduceDIte, Fin.ext_iff] at heq <;>
      exact Subtype.ext (Fin.ext (by omega))
  have hcol : G.Colorable (k - 1) :=
    ⟨Coloring.mk (fun v ↦ f ⟨c v, hnone v⟩) fun {u v} huv heq ↦
      c.valid huv (congrArg Subtype.val (hfinj heq))⟩
  have hle : G.chromaticNumber ≤ (k - 1 : ℕ) := chromaticNumber_le_iff_colorable.mpr hcol
  rw [hχ] at hle
  have hle_nat : k ≤ k - 1 := Nat.cast_le.mp hle
  omega

private lemma corona_bot_chromaticNumber_eq {V : Type u} {G₁ : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (hχ : G₁.chromaticNumber = k) :
    (G₁.corona (⊥ : SimpleGraph (ULift.{u} (Fin k)))).chromaticNumber = k := by
  let W := ULift.{u} (Fin k)
  let G₂ := G₁.corona (⊥ : SimpleGraph W)
  apply le_antisymm
  · rw [chromaticNumber_le_iff_colorable]
    obtain ⟨c₁⟩ := chromaticNumber_le_iff_colorable.mp (by rw [hχ] : G₁.chromaticNumber ≤ k)
    refine ⟨Coloring.mk
      (Sum.elim c₁ fun p ↦ if (c₁ p.1).1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩)
      fun {x y} hxy ↦ ?_⟩
    rcases x with u | p <;> rcases y with v | q
    · exact c₁.valid hxy
    · rcases hxy with rfl; intro heq
      dsimp only [Sum.elim_inl, Sum.elim_inr] at heq
      split_ifs at heq with h0
      · have hval : (c₁ q.1).1 = 1 := congrArg Fin.val heq; omega
      · exact h0 (congrArg Fin.val heq)
    · rcases hxy with rfl; intro heq
      dsimp only [Sum.elim_inl, Sum.elim_inr] at heq
      split_ifs at heq with h0
      · have hval : 1 = (c₁ p.1).1 := congrArg Fin.val heq; omega
      · exact h0 (congrArg Fin.val heq).symm
    · exact False.elim hxy.2
  · calc (k : ℕ∞)
        = G₁.chromaticNumber := hχ.symm
      _ ≤ G₂.chromaticNumber :=
            chromaticNumber_mono_of_hom (Embedding.coronaInl G₁ (⊥ : SimpleGraph W)).toHom

private lemma attach_corona_bot_chromaticNumber_eq {V : Type u} {G₁ : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (hχ : G₁.chromaticNumber = k) :
    (attachGraph (⊥ : SimpleGraph (ULift.{u} Unit)) ⟨()⟩ (Set.range Sum.inl)
      (G₁.corona (⊥ : SimpleGraph (ULift.{u} (Fin k))))).chromaticNumber = (k + 1 : ℕ) := by
  let W := ULift.{u} (Fin k)
  let G₂ := G₁.corona (⊥ : SimpleGraph W)
  let G₃ := attachGraph (⊥ : SimpleGraph (ULift.{u} Unit)) ⟨()⟩ (Set.range Sum.inl) G₂
  apply le_antisymm
  · rw [chromaticNumber_le_iff_colorable]
    have hχ₂ := corona_bot_chromaticNumber_eq hk hχ
    obtain ⟨c₂⟩ := chromaticNumber_le_iff_colorable.mp (by rw [hχ₂] : G₂.chromaticNumber ≤ k)
    refine ⟨Coloring.mk (Sum.elim (fun _ ↦ Fin.last k) fun z ↦ (c₂ z).castSucc)
      fun {x y} hxy ↦ ?_⟩
    rcases x with ⟨⟨⟩⟩ | z <;> rcases y with ⟨⟨⟩⟩ | z'
    · exact False.elim hxy
    · exact (Fin.castSucc_ne_last (c₂ z')).symm
    · exact Fin.castSucc_ne_last (c₂ z)
    · exact (Fin.castSucc_injective k).ne (c₂.valid hxy)
  · have hnc : ¬ G₃.Colorable k := by
      rintro ⟨c₃⟩
      let c₁ : G₁.Coloring (Fin k) :=
        Coloring.mk (fun v ↦ c₃ (.inr (.inl v))) fun {u v} huv ↦ c₃.valid huv
      obtain ⟨v, hv⟩ := surjective_of_coloring_chromaticNumber_eq (by omega) hχ c₁ (c₃ (.inl ⟨()⟩))
      have hadj : G₃.Adj (.inl ⟨()⟩) (.inr (.inl v)) := ⟨rfl, v, rfl⟩
      exact c₃.valid hadj hv.symm
    by_contra hlt
    push Not at hlt
    exact hnc (chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one hlt))

private lemma kSudokuNumber_corona_bot_succ {V : Type u} [Fintype V] {G₁ : SimpleGraph V}
    {k : ℕ} (hk : 2 ≤ k) (hχ : G₁.chromaticNumber = k) :
    (G₁.corona (⊥ : SimpleGraph (ULift.{u} (Fin k)))).kSudokuNumber (k + 1) =
      Fintype.card V * k ∧
    (attachGraph (⊥ : SimpleGraph (ULift.{u} Unit)) ⟨()⟩ (Set.range Sum.inl)
      (G₁.corona (⊥ : SimpleGraph (ULift.{u} (Fin k))))).chromaticSudokuNumber =
      Fintype.card V * k := by
  classical
  let W := ULift.{u} (Fin k)
  let G₂ := G₁.corona (⊥ : SimpleGraph W)
  let G₃ := attachGraph (⊥ : SimpleGraph (ULift.{u} Unit)) ⟨()⟩ (Set.range Sum.inl) G₂
  have hχ₂ := corona_bot_chromaticNumber_eq hk hχ
  have hχ₃ := attach_corona_bot_chromaticNumber_eq hk hχ
  have hcol₂ : G₂.Colorable (k + 1) :=
    (chromaticNumber_le_iff_colorable.mp (by rw [hχ₂] : G₂.chromaticNumber ≤ k)).mono
      (Nat.le_succ k)
  have hcol₃ : G₃.Colorable (k + 1) := chromaticNumber_le_iff_colorable.mp (by rw [hχ₃])
  obtain ⟨c₁⟩ := chromaticNumber_le_iff_colorable.mp (by rw [hχ] : G₁.chromaticNumber ≤ k)
  have hsurj := surjective_of_coloring_chromaticNumber_eq (by omega) hχ c₁
  let C₂ : G₂.Coloring (Fin (k + 1)) :=
    Coloring.mk
      (Sum.elim (fun v ↦ (c₁ v).castSucc) fun p ↦ ((c₁ p.1).castSucc).succAbove p.2.down)
      fun {x y} hxy ↦ by
        rcases x with u | p <;> rcases y with v | q
        · exact (Fin.castSucc_injective k).ne (c₁.valid hxy)
        · rcases hxy with rfl; exact (Fin.succAbove_ne ((c₁ q.1).castSucc) q.2.down).symm
        · rcases hxy with rfl; exact Fin.succAbove_ne ((c₁ p.1).castSucc) p.2.down
        · exact False.elim hxy.2
  let S₂ : Set (V ⊕ (V × W)) := Set.range Sum.inr
  have hS₂_card : S₂.ncard = Fintype.card V * k := by
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_ulift, Fintype.card_fin]
  have hS₂_sudoku : G₂.IsKSudokuColoring (k + 1) (C₂.comap (Embedding.induce S₂).toHom) := by
    rw [isKSudokuColoring_iff]
    refine ⟨C₂, fun _ ↦ rfl, fun C₂' hC₂' ↦ DFunLike.ext _ _ fun x ↦ ?_⟩
    rcases x with v | p
    · by_contra hne
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
      have hp : C₂' (.inr (v, ULift.up j)) = ((c₁ v).castSucc).succAbove j :=
        hC₂' ⟨.inr (v, ULift.up j), (v, ULift.up j), rfl⟩
      exact C₂'.valid (show G₂.Adj (.inl v) (.inr (v, ULift.up j)) from rfl) (hj.symm.trans hp.symm)
    · exact hC₂' ⟨.inr p, p, rfl⟩
  have hleaf₂ : S₂ ⊆ G₂.leafSet := by
    rintro _ ⟨p, rfl⟩; refine ⟨.inl p.1, rfl, fun z hz ↦ ?_⟩
    rcases z with v | q <;> [exact congrArg Sum.inl hz.symm; exact False.elim hz.2]
  have hG₂_eq : G₂.kSudokuNumber (k + 1) = Fintype.card V * k := le_antisymm
    (hS₂_card ▸ kSudokuNumber_le_of_isKSudokuColoring hS₂_sudoku)
    (hS₂_card ▸ (Set.ncard_le_ncard hleaf₂).trans
      (ncard_leafSet_le_kSudokuNumber hcol₂ (by omega)))
  let C₃ : G₃.Coloring (Fin (k + 1)) :=
    Coloring.mk (Sum.elim (fun _ ↦ Fin.last k) C₂) fun {x y} hxy ↦ by
      rcases x with ⟨⟨⟩⟩ | z <;> rcases y with ⟨⟨⟩⟩ | z'
      · exact False.elim hxy
      · obtain ⟨v, rfl⟩ := hxy.2; exact (Fin.castSucc_ne_last (c₁ v)).symm
      · obtain ⟨v, rfl⟩ := hxy.2; exact Fin.castSucc_ne_last (c₁ v)
      · exact C₂.valid hxy
  let S₃ : Set (ULift.{u} Unit ⊕ (V ⊕ (V × W))) :=
    Set.range fun p : V × W ↦ (Sum.inr (Sum.inr p) : ULift.{u} Unit ⊕ (V ⊕ (V × W)))
  have hS₃_inj : Function.Injective (fun p : V × W ↦ (Sum.inr (Sum.inr p) : ULift.{u} Unit ⊕ _)) :=
    (Sum.inr_injective (α := ULift.{u} Unit)).comp (Sum.inr_injective (α := V))
  have hS₃_card : S₃.ncard = Fintype.card V * k := by
    rw [Set.ncard_range_of_injective hS₃_inj, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_ulift, Fintype.card_fin]
  have hS₃_sudoku : G₃.IsKSudokuColoring (k + 1) (C₃.comap (Embedding.induce S₃).toHom) := by
    rw [isKSudokuColoring_iff]
    refine ⟨C₃, fun _ ↦ rfl, fun C₃' hC₃' ↦ DFunLike.ext _ _ fun x ↦ ?_⟩
    have hc₂'_eq : C₃'.comap (attachGraphInrEmb (⊥ : SimpleGraph (ULift.{u} Unit)) ⟨()⟩
        (Set.range Sum.inl) G₂).toHom = C₂ :=
      hS₂_sudoku.eq_of_extends
        (fun z ↦ by
          obtain ⟨p, hp⟩ := z.2
          exact hC₃' ⟨.inr z.1, p, congrArg Sum.inr hp⟩)
        (fun _ ↦ rfl)
    have hinr : ∀ z, C₃' (.inr z) = C₂ z := fun z ↦ DFunLike.congr_fun hc₂'_eq z
    rcases x with ⟨⟨⟩⟩ | z
    · rcases (Fin.lastCases (motive := fun x ↦ x = Fin.last k ∨ ∃ b : Fin k, x = b.castSucc)
          (Or.inl rfl) (fun b ↦ Or.inr ⟨b, rfl⟩) (C₃' (.inl ⟨()⟩))) with hlast | ⟨b, hb⟩
      · exact hlast
      · obtain ⟨v, rfl⟩ := hsurj b
        exact absurd (hb.trans (hinr (.inl v)).symm) (C₃'.valid ⟨rfl, v, rfl⟩)
    · exact hinr z
  have hleaf₃ : S₃ ⊆ G₃.leafSet := by
    rintro _ ⟨p, rfl⟩; refine ⟨.inr (.inl p.1), rfl, fun y hy ↦ ?_⟩
    rcases y with ⟨⟨⟩⟩ | (v | q)
    · exact False.elim (by rcases hy.2 with ⟨v, hv⟩; exact Sum.inl_ne_inr hv)
    · exact congrArg (Sum.inr ∘ Sum.inl) hy.symm
    · exact False.elim hy.2
  have hG₃_eq : G₃.chromaticSudokuNumber = Fintype.card V * k := by
    rw [chromaticSudokuNumber_eq_kSudokuNumber_of_chromaticNumber_eq hχ₃]
    exact le_antisymm (hS₃_card ▸ kSudokuNumber_le_of_isKSudokuColoring hS₃_sudoku)
      (hS₃_card ▸ (Set.ncard_le_ncard hleaf₃).trans
        (ncard_leafSet_le_kSudokuNumber hcol₃ (by omega)))
  exact ⟨hG₂_eq, hG₃_eq⟩

/-- For every finite connected simple graph `G₁` with `G₁.chromaticNumber = k`, there exist finite
connected graphs `G₂` and `G₃` and commuting induced-subgraph embeddings `e₁₂ : G₁ ↪g G₂`,
`e₂₃ : G₂ ↪g G₃`, and `e₁₃ : G₁ ↪g G₃` (`e₁₃ = e₁₂.trans e₂₃`) such that `G₂.chromaticNumber = k`,
`G₃.chromaticNumber = k + 1`, and `G₃.chromaticSudokuNumber = G₂.kSudokuNumber (k + 1)`. -/
theorem exists_induced_supergraph_triple {V : Type u} [Finite V] {G₁ : SimpleGraph V}
    (hconn : G₁.Connected) {k : ℕ} (hχ : G₁.chromaticNumber = k) :
    ∃ (V₂ V₃ : Type u) (_ : Fintype V₂) (_ : Fintype V₃)
      (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃)
      (e₁₂ : G₁ ↪g G₂) (e₂₃ : G₂ ↪g G₃) (e₁₃ : G₁ ↪g G₃),
      e₁₃ = e₁₂.trans e₂₃ ∧
      G₂.Connected ∧ G₃.Connected ∧
      G₂.chromaticNumber = k ∧ G₃.chromaticNumber = (k + 1 : ℕ) ∧
      G₃.chromaticSudokuNumber = G₂.kSudokuNumber (k + 1) := by
  classical
  cases nonempty_fintype V
  have hk1 : 1 ≤ k := by
    by_contra hk0; have h0 : k = 0 := by omega
    exact (colorable_zero_iff.mp (chromaticNumber_le_iff_colorable.mp (by rw [hχ, h0]))).false
      hconn.nonempty.some
  have hconn_ulift : (⊥ : SimpleGraph (ULift.{u} Unit)).Connected :=
    (connected_iff_exists_forall_reachable _).mpr ⟨⟨()⟩, fun ⟨⟨⟩⟩ ↦ Reachable.refl _⟩
  by_cases hk2 : 2 ≤ k
  · let W := ULift.{u} (Fin k)
    let G₂ := G₁.corona (⊥ : SimpleGraph W)
    let G₃ := attachGraph (⊥ : SimpleGraph (ULift.{u} Unit)) ⟨()⟩ (Set.range Sum.inl) G₂
    have e₁₂ : G₁ ↪g G₂ := Embedding.coronaInl G₁ (⊥ : SimpleGraph W)
    have e₂₃ : G₂ ↪g G₃ :=
      attachGraphInrEmb (⊥ : SimpleGraph (ULift.{u} Unit)) ⟨()⟩ (Set.range Sum.inl) G₂
    obtain ⟨hsn₂, hsn₃⟩ := kSudokuNumber_corona_bot_succ hk2 hχ
    exact ⟨V ⊕ (V × W), ULift.{u} Unit ⊕ (V ⊕ (V × W)), inferInstance, inferInstance, G₂, G₃,
      e₁₂, e₂₃, e₁₂.trans e₂₃, rfl,
      hconn.corona _, connected_attachGraph_of_connected hconn_ulift (hconn.corona _)
        ⟨.inl hconn.nonempty.some, hconn.nonempty.some, rfl⟩,
      corona_bot_chromaticNumber_eq hk2 hχ,
      attach_corona_bot_chromaticNumber_eq hk2 hχ, hsn₃.trans hsn₂.symm⟩
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    have hbot : G₁ = ⊥ := colorable_one_iff.mp (chromaticNumber_le_iff_colorable.mp (by rw [hχ]))
    let v₀ : V := hconn.nonempty.some
    have hsub : Subsingleton V := ⟨fun x y ↦ by
      obtain ⟨p⟩ := hconn.preconnected x y
      cases p with | nil => rfl | @cons _ _ _ hadj _ => rw [hbot] at hadj; exact False.elim hadj⟩
    let G₃ := attachGraph (⊥ : SimpleGraph (ULift.{u} Unit)) ⟨()⟩ Set.univ G₁
    have e₂₃ : G₁ ↪g G₃ := attachGraphInrEmb _ _ _ _
    let isoK₂ : G₃ ≃g (⊤ : SimpleGraph (Fin 2)) :=
      { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
        invFun := fun i ↦ if i = 0 then .inl ⟨()⟩ else .inr v₀
        left_inv := fun p ↦ by rcases p with ⟨⟨⟩⟩ | x <;> [rfl; simp [Subsingleton.elim v₀ x]]
        right_inv := fun i ↦ by fin_cases i <;> rfl
        map_rel_iff' := @fun p q ↦ by
          rcases p with ⟨⟨⟩⟩ | x <;> rcases q with ⟨⟨⟩⟩ | y <;> simp [G₃, hbot] }
    have hcardV : Fintype.card V = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨v₀, fun x ↦ Subsingleton.elim x v₀⟩
    have hmax0 : G₁.maxDegree = 0 := by simp [hbot]
    have hsnG₁ : G₁.kSudokuNumber 2 = 1 := by
      have := hconn.nonempty
      rw [(kSudokuNumber_eq_card_iff G₁ 2).mpr (by omega), hcardV]
    refine ⟨V, ULift.{u} Unit ⊕ V, inferInstance, inferInstance, G₁, G₃,
      Embedding.refl, e₂₃, Embedding.refl.trans e₂₃, rfl, hconn,
      connected_attachGraph_of_connected hconn_ulift hconn ⟨v₀, trivial⟩, hχ,
      by simpa using (chromaticNumber_congr isoK₂).trans chromaticNumber_top, ?_⟩
    rw [isoK₂.chromaticSudokuNumber_eq, chromaticSudokuNumber_top, Fintype.card_fin, hsnG₁]

end InducedSupergraphTriple

end Papers.arxiv_2505_04920

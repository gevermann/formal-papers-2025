module

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Papers.arxiv_2512_17071.EdgeColorGadgets
public import Papers.arxiv_2512_17071.FiniteCirculations
public import Papers.arxiv_2512_17071.SurgeryStubs
public import Papers.arxiv_2512_17071.WalkParity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Bipartite Edge-Coloring Circulations and Combinatorial Surgery Piece

Formalizes the bipartite `d`-edge-coloring circulations and the deficit-balanced bipartite
boundary surgery piece from Kun–Tóth (`arXiv:2512.17071`, Section 4.3,
`\label{subsec:edge_coloring}` and `\label{eqn:circulation_from_coloring}`):
1. `bipartiteColorCirc`: the `d` circulations associated with a proper `d`-edge coloring of a
   bipartite `d`-regular graph, with antisymmetry, zero sum, norm-squared `1 / (d - 1)`, and
   off-diagonal inner product `-1 / (d - 1)^2`.
2. `colorSurgeryVertBound`, `ColorSurgeryPiece`, and `exists_colorSurgeryPiece`: balanced vertex
   augmentation and odd-walk gadget subdivision pairing missing colors at boundary stubs without
   parallel edges, preserving proper `d`-edge coloring, bipartiteness, graph homomorphism to `G`,
   and Lipschitz bounds on target potentials.

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

universe u₁ u₂

section BipartiteColorCirculations

/-- Circulation associated with color `i : Fin d` of a proper `d`-edge coloring `edgeCol` on a
bipartite graph `(H, col)`: oriented from `col u = false` to `col v = true`, taking value `1` on
edges of color `i` and `-(1 / (d - 1))` on edges of other colors. -/
noncomputable def bipartiteColorCirc {V : Type*} {d : ℕ} (H : SimpleGraph V)
    (col : V → Bool) (edgeCol : H.EdgeLabeling (Fin d)) (i : Fin d) : V × V → ℝ :=
  fun e ↦ by
    classical
    exact if h : H.Adj e.1 e.2 then
      if col e.1 = false then
        if edgeCol.get e.1 e.2 h = i then (1 : ℝ) else -(1 / ((d - 1 : ℕ) : ℝ))
      else
        if edgeCol.get e.1 e.2 h = i then -(1 : ℝ) else 1 / ((d - 1 : ℕ) : ℝ)
    else 0

lemma bipartiteColorCirc_def {V : Type*} {d : ℕ} (H : SimpleGraph V) (col : V → Bool)
    (edgeCol : H.EdgeLabeling (Fin d)) (i : Fin d) (e : V × V) :
    bipartiteColorCirc H col edgeCol i e = by
      classical
      exact if h : H.Adj e.1 e.2 then
        if col e.1 = false then
          if edgeCol.get e.1 e.2 h = i then (1 : ℝ) else -(1 / ((d - 1 : ℕ) : ℝ))
        else if edgeCol.get e.1 e.2 h = i then -(1 : ℝ) else 1 / ((d - 1 : ℕ) : ℝ)
      else 0 := by rfl

lemma bipartiteColorCirc_of_adj {V : Type*} {d : ℕ} (H : SimpleGraph V) (col : V → Bool)
    (edgeCol : H.EdgeLabeling (Fin d)) (i : Fin d) {u v : V} (h : H.Adj u v) :
    bipartiteColorCirc H col edgeCol i (u, v) =
      if col u = false then
        if edgeCol.get u v h = i then (1 : ℝ) else -(1 / ((d - 1 : ℕ) : ℝ))
      else if edgeCol.get u v h = i then -(1 : ℝ) else 1 / ((d - 1 : ℕ) : ℝ) := by
  classical rw [bipartiteColorCirc_def, dite_eq_left h]

lemma bipartiteColorCirc_of_not_adj {V : Type*} {d : ℕ} (H : SimpleGraph V) (col : V → Bool)
    (edgeCol : H.EdgeLabeling (Fin d)) (i : Fin d) {u v : V} (h : ¬H.Adj u v) :
    bipartiteColorCirc H col edgeCol i (u, v) = 0 := by
  classical rw [bipartiteColorCirc_def, dite_eq_right h]

lemma bipartiteColorCirc_antisymm {V : Type*} {d : ℕ} (H : SimpleGraph V) (col : V → Bool)
    (edgeCol : H.EdgeLabeling (Fin d)) (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    (i : Fin d) (u v : V) :
    bipartiteColorCirc H col edgeCol i (v, u) = -bipartiteColorCirc H col edgeCol i (u, v) := by
  by_cases h : H.Adj u v
  · rw [bipartiteColorCirc_of_adj H col edgeCol i h,
      bipartiteColorCirc_of_adj H col edgeCol i h.symm,
      show edgeCol.get v u h.symm = edgeCol.get u v h from
        congrArg edgeCol (Subtype.ext Sym2.eq_swap)]
    have hne := hcol u v h
    cases hu : col u <;> cases hv : col v <;> simp_all <;> split_ifs <;> ring
  · rw [bipartiteColorCirc_of_not_adj H col edgeCol i h,
      bipartiteColorCirc_of_not_adj H col edgeCol i (fun h' ↦ h h'.symm), neg_zero]

lemma sum_bipartiteColorCirc_eq_zero {V : Type*} {d : ℕ} (hd : 3 ≤ d)
    (H : SimpleGraph V) (col : V → Bool) (edgeCol : H.EdgeLabeling (Fin d)) (e : V × V) :
    ∑ i : Fin d, bipartiteColorCirc H col edgeCol i e = 0 := by
  rcases e with ⟨u, v⟩
  by_cases h : H.Adj u v
  · let c := edgeCol.get u v h
    have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
    simp_rw [bipartiteColorCirc_of_adj H col edgeCol _ h]
    have hsum (x : ℝ) : ∑ i ∈ Finset.univ.erase c,
        (if edgeCol.get u v h = i then x else -(x / ((d - 1 : ℕ) : ℝ))) = -x := by
      rw [Finset.sum_congr rfl fun i hi ↦
          ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hi).symm),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hd1]
    cases col u
    · simp only [c, ↓reduceIte]; rw [hsum 1]; ring
    · simp only [c, Bool.true_eq_false, ↓reduceIte]
      have hs := hsum (-1); simp only [neg_div, neg_neg] at hs; rw [hs]; ring
  · exact Finset.sum_eq_zero fun i _ ↦ bipartiteColorCirc_of_not_adj H col edgeCol i h

lemma abs_bipartiteColorCirc_le {V : Type*} {d : ℕ} (hd : 3 ≤ d)
    (H : SimpleGraph V) (col : V → Bool) (edgeCol : H.EdgeLabeling (Fin d))
    (i : Fin d) (e : V × V) : |bipartiteColorCirc H col edgeCol i e| ≤ 1 := by
  rcases e with ⟨u, v⟩
  by_cases h : H.Adj u v
  · rw [bipartiteColorCirc_of_adj H col edgeCol i h]
    have h1 : (1 : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ d - 1)) (by positivity)
    have h0 : (0 : ℝ) ≤ 1 / ((d - 1 : ℕ) : ℝ) := by positivity
    split_ifs <;> simp only [abs_neg, abs_one, le_refl, abs_of_nonneg h0, h1]
  · rw [bipartiteColorCirc_of_not_adj H col edgeCol i h, abs_zero]; norm_num

lemma bipartiteColorCirc_denom {V : Type*} {d : ℕ} (hd : 3 ≤ d)
    (H : SimpleGraph V) (col : V → Bool) (edgeCol : H.EdgeLabeling (Fin d))
    (i : Fin d) (e : V × V) :
    ∃ z : ℤ, bipartiteColorCirc H col edgeCol i e = (z : ℝ) / ((d - 1 : ℕ) : ℝ) := by
  rcases e with ⟨u, v⟩; have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases h : H.Adj u v
  · rw [bipartiteColorCirc_of_adj H col edgeCol i h]; split_ifs
    · exact ⟨((d - 1 : ℕ) : ℤ), by push_cast; rw [div_self hd1]⟩
    · exact ⟨-1, by push_cast; ring⟩
    · exact ⟨-((d - 1 : ℕ) : ℤ), by push_cast; rw [neg_div, div_self hd1]⟩
    · exact ⟨1, by push_cast; ring⟩
  · rw [bipartiteColorCirc_of_not_adj H col edgeCol i h]; exact ⟨0, by simp⟩

private lemma exists_unique_neighbor_edgeCol_eq {V : Type*} {d : ℕ}
    (H : SimpleGraph V) [H.LocallyFinite] (hdeg : ∀ u, H.degree u = d)
    (edgeCol : H.EdgeLabeling (Fin d)) (hedge : H.IsProperEdgeColoring edgeCol)
    (u : V) (i : Fin d) : ∃! v : V, ∃ h : H.Adj u v, edgeCol.get u v h = i := by
  let f : ↥(H.neighborFinset u) → Fin d :=
    fun v ↦ edgeCol.get u v.1 ((H.mem_neighborFinset u v.1).mp v.2)
  have hinj : Function.Injective f := fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq ↦
    Subtype.ext ((SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hedge) u v₁ v₂
      ((H.mem_neighborFinset u v₁).mp hv₁) ((H.mem_neighborFinset u v₂).mp hv₂) heq)
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree, hdeg u,
      Fintype.card_fin]⟩
  obtain ⟨⟨v₀, hv₀⟩, hv₀_eq⟩ := hbij.surjective i
  refine ⟨v₀, ⟨(H.mem_neighborFinset u v₀).mp hv₀, hv₀_eq⟩, fun v ⟨hadj, hv_eq⟩ ↦ ?_⟩
  exact congrArg Subtype.val
    (hinj (hv_eq.trans hv₀_eq.symm) : (⟨v, (H.mem_neighborFinset u v).mpr hadj⟩ : _) = ⟨v₀, hv₀⟩)

theorem isFiniteCirculation_bipartiteColorCirc {V : Type*} [Fintype V] {d : ℕ}
    (hd : 3 ≤ d) (H : SimpleGraph V) [H.LocallyFinite] (hdeg : ∀ u, H.degree u = d)
    (col : V → Bool) (hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    (edgeCol : H.EdgeLabeling (Fin d)) (hedge : H.IsProperEdgeColoring edgeCol)
    (i : Fin d) : IsFiniteCirculation H (bipartiteColorCirc H col edgeCol i) := by
  classical
  refine isFiniteCirculation_iff.mpr
    ⟨fun u v _ ↦ bipartiteColorCirc_antisymm H col edgeCol hcol i u v, fun u ↦ ?_⟩
  rw [finiteVertexSum_eq_sum_neighborFinset]
  obtain ⟨v₀, ⟨hadj₀, hcol₀⟩, huniq⟩ := exists_unique_neighbor_edgeCol_eq H hdeg edgeCol hedge u i
  have hv₀_mem : v₀ ∈ H.neighborFinset u := (H.mem_neighborFinset u v₀).mpr hadj₀
  have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Finset.add_sum_erase (H.neighborFinset u) _ hv₀_mem]
  have ht0 : bipartiteColorCirc H col edgeCol i (u, v₀) = if col u = false then 1 else -1 := by
    rw [bipartiteColorCirc_of_adj H col edgeCol i hadj₀]
    simp_rw [ite_eq_left_of_eq_true _ _ (eq_true hcol₀)]
  have hts : ∑ v ∈ (H.neighborFinset u).erase v₀,
      bipartiteColorCirc H col edgeCol i (u, v) = if col u = false then -1 else 1 := by
    rw [Finset.sum_congr rfl (g := fun _ ↦
        if col u = false then -(1 / ((d - 1 : ℕ) : ℝ)) else 1 / ((d - 1 : ℕ) : ℝ)) fun v hv ↦ by
        have hadj := (H.mem_neighborFinset u v).mp (Finset.mem_of_mem_erase hv)
        rw [bipartiteColorCirc_of_adj H col edgeCol i hadj]
        simp_rw [ite_eq_right_of_eq_false _ _
          (eq_false fun heq ↦ Finset.ne_of_mem_erase hv (huniq v ⟨hadj, heq⟩))],
      Finset.sum_const, Finset.card_erase_of_mem hv₀_mem, SimpleGraph.card_neighborFinset_eq_degree,
      hdeg u, nsmul_eq_mul]
    cases col u <;> simp [hd1]
  rw [ht0, hts]; cases col u <;> simp

lemma bipartiteColorCirc_normSq {V : Type*} [Fintype V] [Nonempty V] {d : ℕ} (hd : 3 ≤ d)
    (H : SimpleGraph V) [H.LocallyFinite] (hdeg : ∀ u, H.degree u = d)
    (col : V → Bool) (_hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    (edgeCol : H.EdgeLabeling (Fin d)) (hedge : H.IsProperEdgeColoring edgeCol) (i : Fin d) :
    finiteEdgeNormSq H (bipartiteColorCirc H col edgeCol i) = 1 / ((d - 1 : ℕ) : ℝ) := by
  classical
  rw [finiteEdgeNormSq_def, finiteEdgeInner_eq_sum_neighborFinset]
  have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcardV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsq {u v : V} (hadj : H.Adj u v) :
      bipartiteColorCirc H col edgeCol i (u, v) ^ 2 =
      if edgeCol.get u v hadj = i then (1 : ℝ) else 1 / ((d - 1 : ℕ) : ℝ) ^ 2 := by
    rw [bipartiteColorCirc_of_adj H col edgeCol i hadj]; cases col u <;> split_ifs <;> ring
  have hu_sum (u : V) : ∑ v ∈ H.neighborFinset u,
      bipartiteColorCirc H col edgeCol i (u, v) * bipartiteColorCirc H col edgeCol i (u, v) =
      (d : ℝ) / ((d - 1 : ℕ) : ℝ) := by
    obtain ⟨v₀, ⟨hadj₀, hcol₀⟩, huniq⟩ := exists_unique_neighbor_edgeCol_eq H hdeg edgeCol hedge u i
    have hv₀_mem : v₀ ∈ H.neighborFinset u := (H.mem_neighborFinset u v₀).mpr hadj₀
    simp_rw [← sq]
    rw [← Finset.add_sum_erase (H.neighborFinset u) _ hv₀_mem, hsq hadj₀,
      ite_eq_left_of_eq_true _ _ (eq_true hcol₀), Finset.sum_congr rfl fun v hv ↦ by
        have hadj := (H.mem_neighborFinset u v).mp (Finset.mem_of_mem_erase hv)
        rw [hsq hadj, ite_eq_right_of_eq_false _ _
          (eq_false fun heq ↦ Finset.ne_of_mem_erase hv (huniq v ⟨hadj, heq⟩))],
      Finset.sum_const, Finset.card_erase_of_mem hv₀_mem, SimpleGraph.card_neighborFinset_eq_degree,
      hdeg u, nsmul_eq_mul]
    have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast (by omega : d - 1 + 1 = d)
    field_simp [hd1]; linarith
  simp_rw [hu_sum, hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcardV, hd0, hd1]

lemma bipartiteColorCirc_inner_ne {V : Type*} [Fintype V] [Nonempty V] {d : ℕ} (hd : 3 ≤ d)
    (H : SimpleGraph V) [H.LocallyFinite] (hdeg : ∀ u, H.degree u = d)
    (col : V → Bool) (_hcol : ∀ u v, H.Adj u v → col u ≠ col v)
    (edgeCol : H.EdgeLabeling (Fin d)) (hedge : H.IsProperEdgeColoring edgeCol)
    {i j : Fin d} (hij : i ≠ j) :
    finiteEdgeInner H (bipartiteColorCirc H col edgeCol i)
      (bipartiteColorCirc H col edgeCol j) = -(1 / (((d - 1 : ℕ) : ℝ) ^ 2)) := by
  classical
  rw [finiteEdgeInner_eq_sum_neighborFinset]
  have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcardV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hprod {u v : V} (hadj : H.Adj u v) :
      bipartiteColorCirc H col edgeCol i (u, v) * bipartiteColorCirc H col edgeCol j (u, v) =
      if edgeCol.get u v hadj = i ∨ edgeCol.get u v hadj = j
      then -(1 / ((d - 1 : ℕ) : ℝ)) else 1 / ((d - 1 : ℕ) : ℝ) ^ 2 := by
    rw [bipartiteColorCirc_of_adj H col edgeCol i hadj,
      bipartiteColorCirc_of_adj H col edgeCol j hadj]
    by_cases hi : edgeCol.get u v hadj = i <;> by_cases hj : edgeCol.get u v hadj = j
    exacts [absurd (hi.symm.trans hj) hij, by cases col u <;> simp [eq_true hi, eq_false hj],
      by cases col u <;> simp [eq_false hi, eq_true hj],
      by cases col u <;> simp [eq_false hi, eq_false hj] <;> ring]
  have hu_sum (u : V) : ∑ v ∈ H.neighborFinset u,
      bipartiteColorCirc H col edgeCol i (u, v) * bipartiteColorCirc H col edgeCol j (u, v) =
      -((d : ℝ) / ((d - 1 : ℕ) : ℝ) ^ 2) := by
    obtain ⟨vᵢ, ⟨hadjᵢ, hcolᵢ⟩, huniqᵢ⟩ :=
      exists_unique_neighbor_edgeCol_eq H hdeg edgeCol hedge u i
    obtain ⟨vⱼ, ⟨hadjⱼ, hcolⱼ⟩, huniqⱼ⟩ :=
      exists_unique_neighbor_edgeCol_eq H hdeg edgeCol hedge u j
    have hvᵢ_mem : vᵢ ∈ H.neighborFinset u := (H.mem_neighborFinset u vᵢ).mpr hadjᵢ
    have hvⱼ_erase : vⱼ ∈ (H.neighborFinset u).erase vᵢ := Finset.mem_erase.mpr
      ⟨fun heq ↦ by subst heq; exact hij (hcolᵢ.symm.trans hcolⱼ),
        (H.mem_neighborFinset u vⱼ).mpr hadjⱼ⟩
    have hcard : (((H.neighborFinset u).erase vᵢ).erase vⱼ).card = d - 2 := by
      rw [Finset.card_erase_of_mem hvⱼ_erase, Finset.card_erase_of_mem hvᵢ_mem,
        SimpleGraph.card_neighborFinset_eq_degree, hdeg u]; omega
    rw [← Finset.add_sum_erase (H.neighborFinset u) _ hvᵢ_mem,
      ← Finset.add_sum_erase ((H.neighborFinset u).erase vᵢ) _ hvⱼ_erase,
      hprod hadjᵢ, ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hcolᵢ)),
      hprod hadjⱼ, ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hcolⱼ)),
      Finset.sum_congr rfl fun v hv ↦ by
        have hv' := Finset.mem_of_mem_erase hv
        have hadj := (H.mem_neighborFinset u v).mp (Finset.mem_of_mem_erase hv')
        rw [hprod hadj, ite_eq_right_of_eq_false _ _ (eq_false (by
          rintro (heq | heq)
          exacts [Finset.ne_of_mem_erase hv' (huniqᵢ v ⟨hadj, heq⟩),
            Finset.ne_of_mem_erase hv (huniqⱼ v ⟨hadj, heq⟩)]))],
      Finset.sum_const, hcard, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, Nat.cast_sub (by omega : 2 ≤ d),
      Nat.cast_ofNat]
    have hd1' : (d : ℝ) - 1 ≠ 0 := by linarith [show (3 : ℝ) ≤ d by exact_mod_cast hd]
    field_simp [hd1']; ring
  simp_rw [hu_sum, hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcardV, hd0, hd1]

end BipartiteColorCirculations

section ColorSurgeryPieceDecl

/-- Polynomial-in-`d` and linear-in-`(|V|, L₀, |A|)` vertex-count bound for the bipartite
boundary coloring surgery piece. -/
def colorSurgeryVertBound (d cardV : ℕ) : ℕ :=
  2 + 2 * d + 2 * d * (1 + cardV) * (d - 1)

lemma colorSurgeryVertBound_def (d cardV : ℕ) :
    colorSurgeryVertBound d cardV = 2 + 2 * d + 2 * d * (1 + cardV) * (d - 1) := by rfl

/-- Boundary surgery piece attaching to copy-0 boundary stubs `A` via `port`, carrying a
bipartite `d`-edge-colored `SimpleGraph`, a bipartition-preserving homomorphism to `G`, and
`M_n`-Lipschitz potentials matching `potTarget` at `port`. -/
structure ColorSurgeryPiece {V : Type u₁} {ι : Type u₂} [Fintype V] (G : SimpleGraph V)
    (β : ι → V × V → ℚ) (K M_n D_n d L₀ : ℕ) (lo hi : ℝ)
    (A : Finset (CopyStub G β K M_n D_n)) (col : V → Bool)
    (baseEdgeCol : G.EdgeLabeling (Fin d))
    (potTarget : BoxVert V ι K M_n D_n → ι → ℝ) where
  /-- Vertex set of the boundary surgery piece. -/
  Vert : Type (max u₁ u₂)
  /-- Fintype instance on `Vert` (not registered as a global instance). -/
  [fintypeVert : Fintype Vert]
  /-- Decidable equality on `Vert` (not registered as a global instance). -/
  [decEqVert : DecidableEq Vert]
  /-- Simple graph of the surgery piece. -/
  graph : SimpleGraph Vert
  /-- Decidable adjacency on `graph` (not registered as a global instance). -/
  [decRelGraph : DecidableRel graph.Adj]
  /-- Embedding of boundary stubs `↥A` as degree-`(d - 1)` ports. -/
  port : ↥A → Vert
  /-- `port` is injective. -/
  port_inj : Function.Injective port
  /-- Every port vertex has degree `d - 1`. -/
  deg_port : ∀ s : ↥A, graph.degree (port s) = d - 1
  /-- Every non-port vertex has degree `d`. -/
  deg_other : ∀ u : Vert, (∀ s : ↥A, port s ≠ u) → graph.degree u = d
  /-- Every vertex in `Vert` is reachable from some port vertex. -/
  reach_port : ∀ u : Vert, ∃ s : ↥A, graph.Reachable (port s) u
  /-- Graph homomorphism from `graph` into `G`. -/
  hom : graph →g G
  /-- Each port vertex maps to the target endpoint `s.1.1.2` of its stub. -/
  hom_port : ∀ s : ↥A, hom (port s) = s.1.1.2
  /-- Proper 2-coloring of `graph`. -/
  bicol : Vert → Bool
  /-- Adjacent vertices of `graph` receive opposite `bicol` values. -/
  bicol_proper : ∀ u v, graph.Adj u v → bicol u ≠ bicol v
  /-- `bicol` agrees with `col ∘ hom` on every vertex. -/
  bicol_eq_col_hom : ∀ u, bicol u = col (hom u)
  /-- Proper `d`-edge coloring of `graph`. -/
  edgeCol : graph.EdgeLabeling (Fin d)
  /-- `edgeCol` is a proper edge coloring of `graph`. -/
  edgeCol_proper : graph.IsProperEdgeColoring edgeCol
  /-- Incident edges at `port s` avoid the color of the missing stub edge in `baseEdgeCol`. -/
  edgeCol_port_ne : ∀ (s : ↥A) v (h : graph.Adj (port s) v),
    edgeCol.get (port s) v h ≠ baseEdgeCol.get s.1.1.1.1 s.1.1.2 (isCopyStub_iff.mp s.1.2).1
  /-- Coordinate potentials on `Vert`. -/
  pot : ι → Vert → ℝ
  /-- Potentials stay within `[lo, hi]`. -/
  pot_range : ∀ b u, pot b u ∈ Set.Icc lo hi
  /-- Potentials at `port s` agree with `potTarget s.1.1.1`. -/
  pot_port : ∀ b (s : ↥A), pot b (port s) = potTarget s.1.1.1 b
  /-- Potentials change by at most `M_n` across every edge of `graph`. -/
  pot_grad : ∀ b u v, graph.Adj u v → |pot b v - pot b u| ≤ (M_n : ℝ)
  /-- Vertex-count upper bound. -/
  card_le : Fintype.card Vert ≤ colorSurgeryVertBound d (Fintype.card V) * max L₀ 1 * A.card

end ColorSurgeryPieceDecl

section ColorSurgeryConstruction

private def stubBaseColor {V ι : Type*} {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {K M_n D_n d : ℕ} (baseEdgeCol : G.EdgeLabeling (Fin d))
    {A : Finset (CopyStub G β K M_n D_n)} (s : ↥A) : Fin d :=
  baseEdgeCol.get s.1.1.1.1 s.1.1.2 (isCopyStub_iff.mp s.1.2).1

private lemma deficit_balance {V ι : Type*} {G : SimpleGraph V} {β : ι → V × V → ℚ}
    {K M_n D_n d : ℕ} (hd : 3 ≤ d) (col : V → Bool)
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v) (baseEdgeCol : G.EdgeLabeling (Fin d))
    (A : Finset (CopyStub G β K M_n D_n))
    (hα_sum : ∀ i : Fin d, ∑ s ∈ A, bipartiteColorCirc G col baseEdgeCol i (s.1.1.1, s.1.2) = 0) :
    ∃ (k : ℕ) (extraCol : Bool), k ≤ A.card ∧ d * k ≤ (d - 1) * A.card ∧ ∀ i : Fin d,
      (Finset.univ.filter fun s : ↥A ↦ col s.1.1.2 = false ∧ stubBaseColor baseEdgeCol s ≠ i).card +
        (if extraCol = false then k else 0) =
      (Finset.univ.filter fun s : ↥A ↦ col s.1.1.2 = true ∧ stubBaseColor baseEdgeCol s ≠ i).card +
        (if extraCol = true then k else 0) := by
  classical
  let c : ↥A → Fin d := stubBaseColor baseEdgeCol
  let zTerm (s : ↥A) : ℤ := if col s.1.1.2 = true then 1 else -1
  let z (i : Fin d) : ℤ := ∑ s ∈ Finset.univ.filter (fun s : ↥A ↦ c s = i), zTerm s
  have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm (i : Fin d) (s : ↥A) :
      ((d - 1 : ℕ) : ℝ) * bipartiteColorCirc G col baseEdgeCol i (s.1.1.1.1, s.1.1.2) =
        (((if c s = i then (d : ℤ) * zTerm s else 0) - zTerm s : ℤ) : ℝ) := by
    have hadj : G.Adj s.1.1.1.1 s.1.1.2 := (isCopyStub_iff.mp s.1.2).1
    have hne := hcol s.1.1.1.1 s.1.1.2 hadj
    rw [bipartiteColorCirc_of_adj G col baseEdgeCol i hadj]
    change ((d - 1 : ℕ) : ℝ) * (if col s.1.1.1.1 = false then
        if c s = i then (1 : ℝ) else -(1 / ((d - 1 : ℕ) : ℝ))
      else if c s = i then -(1 : ℝ) else 1 / ((d - 1 : ℕ) : ℝ)) = _
    have hcd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    cases h1 : col s.1.1.1.1 <;> cases h2 : col s.1.1.2 <;>
      first | exact absurd (h1.trans h2.symm) hne |
        (simp only [zTerm, h2, Bool.false_eq_true]; split_ifs <;> push_cast <;>
          field_simp [hd1] <;> linarith)
  have hlin (i : Fin d) : (d : ℤ) * z i = ∑ s : ↥A, zTerm s := by
    have h0 := hα_sum i; rw [← Finset.sum_coe_sort A] at h0
    have hint : ∑ s : ↥A, ((if c s = i then (d : ℤ) * zTerm s else 0) - zTerm s) = 0 := by
      exact_mod_cast (by simp_rw [← hterm i, ← Finset.mul_sum, h0, mul_zero] :
        ∑ s : ↥A, (((if c s = i then (d : ℤ) * zTerm s else 0) - zTerm s : ℤ) : ℝ) = 0)
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.mul_sum] at hint
    exact sub_eq_zero.mp hint
  let z₀ : ℤ := z ⟨0, by omega⟩
  have hz_const (i : Fin d) : z i = z₀ :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega)) ((hlin i).trans (hlin ⟨0, by omega⟩).symm)
  have hz_abs (i : Fin d) : (z i).natAbs ≤ (Finset.univ.filter fun s : ↥A ↦ c s = i).card := by
    have h1 := Finset.abs_sum_le_sum_abs zTerm (Finset.univ.filter fun s : ↥A ↦ c s = i)
    rw [Finset.sum_congr rfl fun s _ ↦ (by dsimp [zTerm]; split_ifs <;> norm_num : |zTerm s| = 1),
      Finset.sum_const, nsmul_eq_mul, mul_one, ← Int.natCast_natAbs] at h1
    exact Int.ofNat_le.mp h1
  have hdz_le : d * z₀.natAbs ≤ A.card := calc
    d * z₀.natAbs = ∑ i : Fin d, (z i).natAbs := by
        simp_rw [hz_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ i : Fin d, (Finset.univ.filter fun s : ↥A ↦ c s = i).card :=
        Finset.sum_le_sum fun i _ ↦ hz_abs i
    _ = A.card := by
        rw [← Fintype.card_coe A, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
          (f := c) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  let k := (d - 1) * z₀.natAbs; let extraCol : Bool := decide (z₀ < 0)
  refine ⟨k, extraCol, le_trans (Nat.mul_le_mul_right _ (Nat.sub_le d 1)) hdz_le,
    by calc d * k = (d - 1) * (d * z₀.natAbs) := by dsimp [k]; ring
        _ ≤ (d - 1) * A.card := Nat.mul_le_mul_left _ hdz_le, fun i ↦ ?_⟩
  have hfib_sum : ∑ s ∈ Finset.univ.filter (fun s : ↥A ↦ c s ≠ i), zTerm s =
      ((d - 1 : ℕ) : ℤ) * z₀ := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ↥A)
      (fun s ↦ c s = i) zTerm
    have hzi : ∑ s ∈ Finset.univ.filter (fun s : ↥A ↦ c s = i), zTerm s = z₀ := hz_const i
    have hcd1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    rw [hzi, (hlin ⟨0, by omega⟩).symm] at hsplit; rw [hcd1]; linarith
  have hsplit_sum : ∑ s ∈ Finset.univ.filter (fun s : ↥A ↦ c s ≠ i), zTerm s =
      ((Finset.univ.filter fun s : ↥A ↦ col s.1.1.2 = true ∧ c s ≠ i).card : ℤ) -
      ((Finset.univ.filter fun s : ↥A ↦ col s.1.1.2 = false ∧ c s ≠ i).card : ℤ) := by
    simp only [Finset.card_filter, Finset.sum_filter, Nat.cast_sum, zTerm]
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    cases col s.1.1.2 <;> by_cases hci : c s = i <;> simp [hci]
  have hdiff := hsplit_sum.symm.trans hfib_sum
  rw [← Int.ofNat_inj]; push_cast
  by_cases hneg : z₀ < 0
  · simp only [show extraCol = true from decide_eq_true hneg, Bool.true_eq_false, ↓reduceIte,
      add_zero, k, Nat.cast_mul, Int.ofNat_natAbs_of_nonpos hneg.le]
    dsimp only [c] at hdiff; linarith
  · simp only [show extraCol = false from decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte,
      add_zero, k, Nat.cast_mul, Int.natAbs_of_nonneg (not_lt.mp hneg)]
    dsimp only [c] at hdiff; linarith

private abbrev ColorSubdivVert (BaseVert : Type*) (d numPairs : ℕ) (m : Fin numPairs → ℕ) :=
  BaseVert ⊕ (Σ p : Fin numPairs, GadVert d (m p))

private def colorSubdivAdj {BaseVert : Type*} (d : ℕ) {numPairs : ℕ}
    (pairA pairB : Fin numPairs → BaseVert) {m : Fin numPairs → ℕ} (hm : ∀ p, 1 ≤ m p) :
    ColorSubdivVert BaseVert d numPairs m → ColorSubdivVert BaseVert d numPairs m → Prop
  | Sum.inl _, Sum.inl _ => False
  | Sum.inl a, Sum.inr ⟨p, z⟩ =>
      (a = pairA p ∧ z = gadLeft d (m p)) ∨ (a = pairB p ∧ z = gadRight d (m p))
  | Sum.inr ⟨p, z⟩, Sum.inl a =>
      (a = pairA p ∧ z = gadLeft d (m p)) ∨ (a = pairB p ∧ z = gadRight d (m p))
  | Sum.inr ⟨p₁, z₁⟩, Sum.inr ⟨p₂, z₂⟩ =>
      ∃ h : p₁ = p₂, (gadGraph d (m p₁) (hm p₁)).Adj z₁ (h ▸ z₂)

private def colorSubdivGraph {BaseVert : Type*} (d : ℕ) {numPairs : ℕ}
    (pairA pairB : Fin numPairs → BaseVert) {m : Fin numPairs → ℕ} (hm : ∀ p, 1 ≤ m p) :
    SimpleGraph (ColorSubdivVert BaseVert d numPairs m) where
  Adj := colorSubdivAdj d pairA pairB hm
  symm := ⟨fun x y h ↦ by
    rcases x with _ | ⟨_, _⟩ <;> rcases y with _ | ⟨_, _⟩ <;>
      first | exact h | (obtain ⟨rfl, hz⟩ := h; exact ⟨rfl, hz.symm⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases x with _ | ⟨p, z⟩
    · exact h
    · rcases h with ⟨hp, hz⟩; rw [Subsingleton.elim hp rfl] at hz
      exact (gadGraph d (m p) (hm p)).loopless.irrefl z hz⟩

private noncomputable def colorSubdivEdgeCol {BaseVert : Type*} (d : ℕ) {numPairs : ℕ}
    (pairA pairB : Fin numPairs → BaseVert) (color : Fin numPairs → Fin d)
    {m : Fin numPairs → ℕ} (hm : ∀ p, 1 ≤ m p) :
    (colorSubdivGraph d pairA pairB hm).EdgeLabeling (Fin d) :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y h ↦ match x, y, h with
      | Sum.inl _, Sum.inl _, h => False.elim h
      | Sum.inl _, Sum.inr ⟨p, _⟩, _ => color p
      | Sum.inr ⟨p, _⟩, Sum.inl _, _ => color p
      | Sum.inr ⟨p₁, z₁⟩, Sum.inr ⟨p₂, z₂⟩, h =>
          have h' : ∃ hp : p₁ = p₂, (gadGraph d (m p₁) (hm p₁)).Adj z₁ (hp ▸ z₂) := h
          (gadEdgeColor d (m p₁) (hm p₁) (color p₁)).get z₁ (h'.1 ▸ z₂) h'.2)
    (fun x y h ↦ by
      rcases x with _ | ⟨p₁, z₁⟩ <;> rcases y with _ | ⟨p₂, z₂⟩ <;>
        first | exact False.elim h | rfl |
          (obtain ⟨rfl, _⟩ := h
           exact congrArg (gadEdgeColor d (m p₁) (hm p₁) (color p₁)) (Subtype.ext Sym2.eq_swap)))

private lemma isProperEdgeColoring_colorSubdivEdgeCol {BaseVert : Type*} (d : ℕ) {numPairs : ℕ}
    (pairA pairB : Fin numPairs → BaseVert) (color : Fin numPairs → Fin d)
    {m : Fin numPairs → ℕ} (hm : ∀ p, 1 ≤ m p) (bicol_base : BaseVert → Bool)
    (hbA : ∀ p, bicol_base (pairA p) = false) (hbB : ∀ p, bicol_base (pairB p) = true)
    (hinjA : ∀ p₁ p₂, pairA p₁ = pairA p₂ → color p₁ = color p₂ → p₁ = p₂)
    (hinjB : ∀ p₁ p₂, pairB p₁ = pairB p₂ → color p₁ = color p₂ → p₁ = p₂) :
    (colorSubdivGraph d pairA pairB hm).IsProperEdgeColoring
      (colorSubdivEdgeCol d pairA pairB color hm) := by
  rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
  let g := colorSubdivGraph d pairA pairB hm
  let ec := colorSubdivEdgeCol d pairA pairB color hm
  have hinr_inl {a : BaseVert} {p : Fin numPairs} {z : GadVert d (m p)}
      {p' : Fin numPairs} {z' : GadVert d (m p')}
      (h1 : g.Adj (Sum.inr ⟨p, z⟩) (Sum.inl a)) (h2 : g.Adj (Sum.inr ⟨p, z⟩) (Sum.inr ⟨p', z'⟩)) :
      ec.get _ _ h1 ≠ ec.get _ _ h2 := fun heq ↦ by
    rcases h2 with ⟨rfl, hz'⟩; dsimp only at hz'
    change color p = (gadEdgeColor d (m p) (hm p) (color p)).get z z' hz' at heq
    rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    exacts [gadEdgeColor_left_ne (hm p) (color p) hz' heq.symm,
      gadEdgeColor_right_ne (hm p) (color p) hz' heq.symm]
  intro v w₁ w₂ h₁ h₂ heq
  rcases v with a | ⟨p, z⟩
  · rcases w₁ with _ | ⟨p₁, z₁⟩; · exact False.elim h₁
    rcases w₂ with _ | ⟨p₂, z₂⟩; · exact False.elim h₂
    change color p₁ = color p₂ at heq
    rcases h₁ with ⟨ha1, hz1⟩ | ⟨ha1, hz1⟩ <;> rcases h₂ with ⟨ha2, hz2⟩ | ⟨ha2, hz2⟩
    · obtain rfl : p₁ = p₂ := hinjA p₁ p₂ (ha1.symm.trans ha2) heq; rw [hz1, hz2]
    · exact absurd ((ha1 ▸ hbA p₁).symm.trans (ha2 ▸ hbB p₂)) Bool.false_ne_true
    · exact absurd ((ha2 ▸ hbA p₂).symm.trans (ha1 ▸ hbB p₁)) Bool.false_ne_true
    · obtain rfl : p₁ = p₂ := hinjB p₁ p₂ (ha1.symm.trans ha2) heq; rw [hz1, hz2]
  · rcases w₁ with a₁ | ⟨p₁, z₁⟩ <;> rcases w₂ with a₂ | ⟨p₂, z₂⟩
    · rcases h₁ with ⟨rfl, hz1⟩ | ⟨rfl, hz1⟩ <;> rcases h₂ with ⟨rfl, hz2⟩ | ⟨rfl, hz2⟩
      exacts [rfl, absurd (hz1.symm.trans hz2) (gadLeft_ne_gadRight d (m p)),
        absurd (hz1.symm.trans hz2) (gadRight_ne_gadLeft d (m p)), rfl]
    · exact absurd heq (hinr_inl h₁ h₂)
    · exact absurd heq.symm (hinr_inl h₂ h₁)
    · rcases h₁ with ⟨rfl, hz₁⟩; rcases h₂ with ⟨rfl, hz₂⟩; dsimp only at hz₁ hz₂
      have hpr := SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp
        (isProperEdgeColoring_gadEdgeColor (hm p) (color p))
      exact congrArg (fun q : GadVert d (m p) ↦
        (Sum.inr ⟨p, q⟩ : ColorSubdivVert BaseVert d numPairs m)) (hpr z z₁ z₂ hz₁ hz₂ heq)

private lemma colorSubdivGraph_degree_inr {BaseVert : Type*} (d : ℕ) {numPairs : ℕ}
    (hd : 3 ≤ d) (pairA pairB : Fin numPairs → BaseVert) {m : Fin numPairs → ℕ}
    (hm : ∀ p, 1 ≤ m p) [(colorSubdivGraph d pairA pairB hm).LocallyFinite]
    (p : Fin numPairs) (z : GadVert d (m p)) :
    (colorSubdivGraph d pairA pairB hm).degree (Sum.inr ⟨p, z⟩) = d := by
  classical
  let injr : GadVert d (m p) → ColorSubdivVert BaseVert d numPairs m := fun z' ↦ Sum.inr ⟨p, z'⟩
  have hinj : Function.Injective injr := fun _ _ h ↦
    eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj h)).2
  have hcard z₀ : (((gadGraph d (m p) (hm p)).neighborFinset z₀).image injr).card =
      (gadGraph d (m p) (hm p)).degree z₀ := by
    rw [Finset.card_image_of_injective _ hinj, SimpleGraph.degree]
  have hnot z₀ a₀ : Sum.inl a₀ ∉ ((gadGraph d (m p) (hm p)).neighborFinset z₀).image injr :=
    fun h ↦ by rcases Finset.mem_image.mp h with ⟨_, _, heq⟩; exact Sum.inr_ne_inl heq
  have hinr_iff (z₀ : GadVert d (m p)) (p' : Fin numPairs) (z' : GadVert d (m p')) :
      (colorSubdivGraph d pairA pairB hm).Adj (Sum.inr ⟨p, z₀⟩) (Sum.inr ⟨p', z'⟩) ↔
        Sum.inr ⟨p', z'⟩ ∈ ((gadGraph d (m p) (hm p)).neighborFinset z₀).image injr := by
    refine ⟨fun ⟨hp, hz⟩ ↦ ?_, fun h ↦ ?_⟩
    · subst hp; exact Finset.mem_image.mpr ⟨z', (SimpleGraph.mem_neighborFinset _ _ _).mpr hz, rfl⟩
    · rcases Finset.mem_image.mp h with ⟨z₁, hz₁, hsig⟩
      obtain ⟨hp, hzeq⟩ := Sigma.ext_iff.mp (Sum.inr.inj hsig)
      dsimp only at hp hzeq; subst hp; obtain rfl := eq_of_heq hzeq
      exact ⟨rfl, (SimpleGraph.mem_neighborFinset _ _ _).mp hz₁⟩
  have hins (z₀ : GadVert d (m p)) (a₀ : BaseVert)
      (ha : ∀ a, (colorSubdivGraph d pairA pairB hm).Adj (Sum.inr ⟨p, z₀⟩) (Sum.inl a) ↔ a = a₀) :
      (colorSubdivGraph d pairA pairB hm).neighborFinset (Sum.inr ⟨p, z₀⟩) =
        insert (Sum.inl a₀) (((gadGraph d (m p) (hm p)).neighborFinset z₀).image injr) := by
    ext (a | ⟨p', z'⟩)
    · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Sum.inl.injEq,
        Finset.mem_image]
      exact (ha a).trans ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _, h'⟩ ↦ absurd h' Sum.inr_ne_inl⟩
    · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, reduceCtorEq, false_or]
      exact hinr_iff z₀ p' z'
  induction z using gadVert_cases with
  | hL =>
    rw [SimpleGraph.degree, hins (gadLeft d (m p)) (pairA p) (fun a ↦ by
        change ((a = pairA p ∧ gadLeft d (m p) = gadLeft d (m p)) ∨ _) ↔ _; simp),
      Finset.card_insert_of_notMem (hnot _ _), hcard, gadGraph_degree_leftEnd (hm p)]; omega
  | hR =>
    rw [SimpleGraph.degree, hins (gadRight d (m p)) (pairB p) (fun a ↦ by
        change (_ ∨ (a = pairB p ∧ gadRight d (m p) = gadRight d (m p))) ↔ _; simp),
      Finset.card_insert_of_notMem (hnot _ _), hcard, gadGraph_degree_rightEnd (hm p)]; omega
  | hM l j =>
    have hnf : (colorSubdivGraph d pairA pairB hm).neighborFinset (Sum.inr ⟨p, gadLayer l j⟩) =
        ((gadGraph d (m p) (hm p)).neighborFinset (gadLayer l j)).image injr := by
      ext (a | ⟨p', z'⟩)
      · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
        refine ⟨fun h ↦ ?_, fun ⟨_, _, h⟩ ↦ absurd h Sum.inr_ne_inl⟩
        rcases h with ⟨_, h⟩ | ⟨_, h⟩
        exacts [absurd h (gadLayer_ne_gadLeft l j), absurd h (gadLayer_ne_gadRight l j)]
      · simp only [SimpleGraph.mem_neighborFinset]; exact hinr_iff (gadLayer l j) p' z'
    rw [SimpleGraph.degree, hnf, hcard, gadGraph_degree_layer (by omega) (hm p) l j]

private lemma colorSubdivGraph_degree_inl {BaseVert : Type*} (d : ℕ) {numPairs : ℕ}
    (hd : 3 ≤ d) (pairA pairB pair : Fin numPairs → BaseVert) {m : Fin numPairs → ℕ}
    (hm : ∀ p, 1 ≤ m p) [(colorSubdivGraph d pairA pairB hm).LocallyFinite]
    (color : Fin numPairs → Fin d) (needSet : Fin d → Finset BaseVert)
    (zEnd : ∀ p, GadVert d (m p)) (a : BaseVert) [∀ i, Decidable (a ∈ needSet i)]
    (hadj_iff : ∀ p z, (colorSubdivGraph d pairA pairB hm).Adj (Sum.inl a) (Sum.inr ⟨p, z⟩) ↔
      a = pair p ∧ z = zEnd p) (hmem : ∀ p, pair p ∈ needSet (color p))
    (hinj : ∀ p₁ p₂, pair p₁ = pair p₂ → color p₁ = color p₂ → p₁ = p₂)
    (hsurj : ∀ i, a ∈ needSet i → ∃ p, pair p = a ∧ color p = i) :
    (colorSubdivGraph d pairA pairB hm).degree (Sum.inl a) =
      (Finset.univ.filter fun i : Fin d ↦ a ∈ needSet i).card := by
  classical
  let g := colorSubdivGraph d pairA pairB hm
  rw [SimpleGraph.degree]
  refine Finset.card_bij
    (fun y _ ↦ match y with | Sum.inl _ => (⟨0, by omega⟩ : Fin d) | Sum.inr ⟨p, _⟩ => color p)
    (fun y hy ↦ by
      rcases y with b | ⟨p, z⟩; · exact False.elim ((g.mem_neighborFinset _ _).mp hy)
      obtain ⟨rfl, _⟩ := (hadj_iff p z).mp ((g.mem_neighborFinset _ _).mp hy)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem p⟩)
    (fun y₁ hy₁ y₂ hy₂ heq ↦ by
      rcases y₁ with _ | ⟨p₁, z₁⟩; · exact False.elim ((g.mem_neighborFinset _ _).mp hy₁)
      rcases y₂ with _ | ⟨p₂, z₂⟩; · exact False.elim ((g.mem_neighborFinset _ _).mp hy₂)
      obtain ⟨ha1, rfl⟩ := (hadj_iff p₁ z₁).mp ((g.mem_neighborFinset _ _).mp hy₁)
      obtain ⟨ha2, rfl⟩ := (hadj_iff p₂ z₂).mp ((g.mem_neighborFinset _ _).mp hy₂)
      obtain rfl : p₁ = p₂ := hinj p₁ p₂ (ha1.symm.trans ha2) heq; rfl)
    (fun i hi ↦ by
      obtain ⟨p, hp, rfl⟩ := hsurj i (Finset.mem_filter.mp hi).2
      exact ⟨Sum.inr ⟨p, zEnd p⟩,
        (g.mem_neighborFinset _ _).mpr ((hadj_iff p (zEnd p)).mpr ⟨hp.symm, rfl⟩), rfl⟩)

private def colorSubdivHom {V BaseVert : Type*} {G : SimpleGraph V} (d : ℕ) {numPairs : ℕ}
    (pairA pairB : Fin numPairs → BaseVert) {m : Fin numPairs → ℕ} (hm : ∀ p, 1 ≤ m p)
    (hom_base : BaseVert → V) (w : ∀ p, G.Walk (hom_base (pairA p)) (hom_base (pairB p)))
    (hw : ∀ p, (w p).length = 2 * m p + 3) : colorSubdivGraph d pairA pairB hm →g G where
  toFun | Sum.inl a => hom_base a | Sum.inr ⟨p, z⟩ => (w p).getVert (gadDepth z + 1)
  map_rel' := fun {x y} hadj ↦ by
    have hL p := (w p).adj_getVert_succ (i := 0) (by rw [hw p]; omega)
    have hR p : G.Adj ((w p).getVert (2 * m p + 2)) (hom_base (pairB p)) := by
      simpa [show 2 * m p + 2 + 1 = (w p).length by rw [hw p], SimpleGraph.Walk.getVert_length]
        using (w p).adj_getVert_succ (i := 2 * m p + 2) (by rw [hw p]; omega)
    rcases x with a | ⟨p₁, z₁⟩ <;> rcases y with b | ⟨p₂, z₂⟩
    · exact False.elim hadj
    · rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [by simpa using hL p₂, by simpa using (hR p₂).symm]
    · rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [by simpa using (hL p₁).symm, by simpa using hR p₁]
    · rcases hadj with ⟨rfl, hz⟩; dsimp only at hz ⊢
      have h1 := gadDepth_le z₁; have h2 := gadDepth_le z₂
      rcases gadDepth_eq_of_adj (hm p₁) hz with hdep | hdep
      · rw [hdep]; exact (w p₁).adj_getVert_succ (i := gadDepth z₁ + 1) (by rw [hw p₁]; omega)
      · rw [hdep]
        exact ((w p₁).adj_getVert_succ (i := gadDepth z₂ + 1) (by rw [hw p₁]; omega)).symm

private noncomputable def colorSubdivPot {BaseVert : Type*} (d : ℕ) {numPairs : ℕ}
    (pairA pairB : Fin numPairs → BaseVert) (m : Fin numPairs → ℕ) (h : BaseVert → ℝ) :
    ColorSubdivVert BaseVert d numPairs m → ℝ
  | Sum.inl a => h a
  | Sum.inr ⟨p, z⟩ =>
      h (pairA p) + (h (pairB p) - h (pairA p)) *
        (((gadDepth z + 1 : ℕ) : ℝ) / ((2 * m p + 3 : ℕ) : ℝ))

private lemma colorSubdivPot_mem_Icc {BaseVert : Type*} (d : ℕ) {numPairs : ℕ}
    (pairA pairB : Fin numPairs → BaseVert) (m : Fin numPairs → ℕ) {h : BaseVert → ℝ} {lo hi : ℝ}
    (hh : ∀ a, h a ∈ Set.Icc lo hi) (u : ColorSubdivVert BaseVert d numPairs m) :
    colorSubdivPot d pairA pairB m h u ∈ Set.Icc lo hi := by
  rcases u with a | ⟨p, z⟩; · exact hh a
  have hden : (0 : ℝ) < ((2 * m p + 3 : ℕ) : ℝ) := by positivity
  have ht0 : (0 : ℝ) ≤ ((gadDepth z + 1 : ℕ) : ℝ) / ((2 * m p + 3 : ℕ) : ℝ) := by positivity
  have ht1 : ((gadDepth z + 1 : ℕ) : ℝ) / ((2 * m p + 3 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hden).mpr (by exact_mod_cast (by have := gadDepth_le z; omega :
      gadDepth z + 1 ≤ 2 * m p + 3))
  rw [show colorSubdivPot d pairA pairB m h (Sum.inr ⟨p, z⟩) =
      (1 - ((gadDepth z + 1 : ℕ) : ℝ) / ((2 * m p + 3 : ℕ) : ℝ)) * h (pairA p) +
      (((gadDepth z + 1 : ℕ) : ℝ) / ((2 * m p + 3 : ℕ) : ℝ)) * h (pairB p) by
    dsimp [colorSubdivPot]; ring]
  exact ⟨by nlinarith [(hh (pairA p)).1, (hh (pairB p)).1],
    by nlinarith [(hh (pairA p)).2, (hh (pairB p)).2]⟩

private lemma abs_colorSubdivPot_sub_le {BaseVert : Type*} (d : ℕ) {numPairs : ℕ}
    (pairA pairB : Fin numPairs → BaseVert) {m : Fin numPairs → ℕ} (hm : ∀ p, 1 ≤ m p)
    (h : BaseVert → ℝ) {C : ℝ}
    (hgad : ∀ p, |h (pairB p) - h (pairA p)| / ((2 * m p + 3 : ℕ) : ℝ) ≤ C)
    {u v : ColorSubdivVert BaseVert d numPairs m}
    (hadj : (colorSubdivGraph d pairA pairB hm).Adj u v) :
    |colorSubdivPot d pairA pairB m h v - colorSubdivPot d pairA pairB m h u| ≤ C := by
  let lin (p : Fin numPairs) (k : ℕ) : ℝ :=
    h (pairA p) + (h (pairB p) - h (pairA p)) * ((k : ℝ) / ((2 * m p + 3 : ℕ) : ℝ))
  have hstep {p : Fin numPairs} {k₁ k₂ : ℕ} (hk : k₂ = k₁ + 1 ∨ k₁ = k₂ + 1) :
      |lin p k₂ - lin p k₁| ≤ C := by
    have hden : (0 : ℝ) < ((2 * m p + 3 : ℕ) : ℝ) := by positivity
    have h1 : |(k₂ : ℝ) - k₁| = 1 := by rcases hk with rfl | rfl <;> (push_cast; ring_nf; norm_num)
    rw [show lin p k₂ - lin p k₁ =
        (h (pairB p) - h (pairA p)) * (((k₂ : ℝ) - k₁) / ((2 * m p + 3 : ℕ) : ℝ)) by
      dsimp [lin]; ring, abs_mul, abs_div, abs_of_pos hden, h1, mul_one_div]
    exact hgad p
  have hinl_inr (a : BaseVert) (p : Fin numPairs) (z : GadVert d (m p))
      (hadj' : (colorSubdivGraph d pairA pairB hm).Adj (Sum.inl a) (Sum.inr ⟨p, z⟩)) :
      |colorSubdivPot d pairA pairB m h (Sum.inr ⟨p, z⟩) -
        colorSubdivPot d pairA pairB m h (Sum.inl a)| ≤ C := by
    rcases hadj' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show colorSubdivPot d pairA pairB m h (Sum.inr ⟨p, gadLeft d (m p)⟩) = lin p 1 by
          dsimp [colorSubdivPot, lin]; rw [gadDepth_left],
        show colorSubdivPot d pairA pairB m h (Sum.inl (pairA p)) = lin p 0 by
          dsimp [colorSubdivPot, lin]; ring]; exact hstep (Or.inl rfl)
    · rw [show colorSubdivPot d pairA pairB m h (Sum.inr ⟨p, gadRight d (m p)⟩) =
          lin p (2 * m p + 2) by dsimp [colorSubdivPot, lin]; rw [gadDepth_right],
        show colorSubdivPot d pairA pairB m h (Sum.inl (pairB p)) = lin p (2 * m p + 3) by
          dsimp [colorSubdivPot, lin]; rw [div_self (by positivity)]; ring]
      exact hstep (Or.inr rfl)
  rcases u with a | ⟨p₁, z₁⟩ <;> rcases v with b | ⟨p₂, z₂⟩
  · exact False.elim hadj
  · exact hinl_inr a p₂ z₂ hadj
  · rw [abs_sub_comm]; exact hinl_inr b p₁ z₁ hadj.symm
  · rcases hadj with ⟨rfl, hz⟩; dsimp only at hz
    rcases gadDepth_eq_of_adj (hm p₁) hz with hdep | hdep
    exacts [hstep (Or.inl (by omega)), hstep (Or.inr (by omega))]

private lemma colorSubdivVert_card_le {d A_card k numPairs cardV L₀ : ℕ}
    (hk : k ≤ A_card) (hnp : numPairs ≤ (d - 1) * A_card)
    {m : Fin numPairs → ℕ} (hm_le : ∀ p, m p ≤ (1 + cardV) * max L₀ 1) :
    A_card + k + ∑ p : Fin numPairs, Fintype.card (GadVert d (m p)) ≤
      colorSurgeryVertBound d cardV * max L₀ 1 * A_card := by
  have hM : 1 ≤ max L₀ 1 := le_max_right L₀ 1
  have hsum : ∑ p : Fin numPairs, Fintype.card (GadVert d (m p)) ≤
      (d - 1) * A_card * (2 + 2 * (1 + cardV) * max L₀ 1 * (d - 1)) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ 2 + 2 * (1 + cardV) * max L₀ 1 * (d - 1))
        fun p _ ↦ ?_).trans ?_
    · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
      have := hm_le p; nlinarith
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hnp
  have htot : 2 + 2 * (d - 1) + 2 * (d - 1) * (1 + cardV) * (d - 1) * max L₀ 1 ≤
      colorSurgeryVertBound d cardV * max L₀ 1 := by
    rw [colorSurgeryVertBound_def]
    have h1 : 2 * (d - 1) ≤ 2 * d * max L₀ 1 := le_trans (by omega) (Nat.le_mul_of_pos_right _ hM)
    have h2 : 2 * (d - 1) * (1 + cardV) * (d - 1) * max L₀ 1 ≤ 2 * d * (1 + cardV) * (d - 1) *
      max L₀ 1 := by gcongr; omega
    nlinarith
  calc A_card + k + ∑ p : Fin numPairs, Fintype.card (GadVert d (m p))
      ≤ 2 * A_card + (d - 1) * A_card * (2 + 2 * (1 + cardV) * max L₀ 1 * (d - 1)) := by omega
    _ = (2 + 2 * (d - 1) + 2 * (d - 1) * (1 + cardV) * (d - 1) * max L₀ 1) * A_card := by ring
    _ ≤ colorSurgeryVertBound d cardV * max L₀ 1 * A_card := Nat.mul_le_mul_right A_card htot

private noncomputable def colorSubdivPiece {V : Type u₁} {ι : Type u₂} [Fintype V]
    {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n d L₀ : ℕ} {lo hi : ℝ} {col : V → Bool}
    (hd : 3 ≤ d) (hcol : ∀ u v, G.Adj u v → col u ≠ col v) (A : Finset (CopyStub G β K M_n D_n))
    (baseEdgeCol : G.EdgeLabeling (Fin d)) (potTarget : BoxVert V ι K M_n D_n → ι → ℝ)
    {k : ℕ} (hk_le : k ≤ A.card) (extraCol : Bool) (bicol_base : (↥A ⊕ Fin k) → Bool)
    (hom_base : (↥A ⊕ Fin k) → V) (hport_hom : ∀ s : ↥A, hom_base (Sum.inl s) = s.1.1.2)
    (need : Bool → Fin d → Finset (↥A ⊕ Fin k))
    (hneed_port : ∀ (s : ↥A) (b : Bool) (i : Fin d),
      Sum.inl s ∈ need b i ↔ bicol_base (Sum.inl s) = b ∧ stubBaseColor baseEdgeCol s ≠ i)
    (hneed_extra : ∀ (e : Fin k) (b : Bool) (i : Fin d), Sum.inr e ∈ need b i ↔ extraCol = b)
    (hb_extra : ∀ e : Fin k, bicol_base (Sum.inr e) = extraCol)
    {numPairs : ℕ} (hnp : numPairs ≤ (d - 1) * A.card) (color : Fin numPairs → Fin d)
    (pairA pairB : Fin numPairs → ↥A ⊕ Fin k)
    (pairA_mem : ∀ p, pairA p ∈ need false (color p))
    (pairB_mem : ∀ p, pairB p ∈ need true (color p))
    (hbA : ∀ p, bicol_base (pairA p) = false) (hbB : ∀ p, bicol_base (pairB p) = true)
    (hinjA : ∀ p₁ p₂, pairA p₁ = pairA p₂ → color p₁ = color p₂ → p₁ = p₂)
    (hinjB : ∀ p₁ p₂, pairB p₁ = pairB p₂ → color p₁ = color p₂ → p₁ = p₂)
    (hsurjA : ∀ a i, a ∈ need false i → ∃ p, pairA p = a ∧ color p = i)
    (hsurjB : ∀ b i, b ∈ need true i → ∃ p, pairB p = b ∧ color p = i)
    (m : Fin numPairs → ℕ) (hm : ∀ p, 1 ≤ m p) (hm_geL : ∀ p, max L₀ 1 ≤ m p)
    (hm_le : ∀ p, m p ≤ (1 + Fintype.card V) * max L₀ 1)
    (w : ∀ p, G.Walk (hom_base (pairA p)) (hom_base (pairB p)))
    (hw : ∀ p, (w p).length = 2 * m p + 3) (pot_base : ι → (↥A ⊕ Fin k) → ℝ)
    (hpot_base_port : ∀ b (s : ↥A), pot_base b (Sum.inl s) = potTarget s.1.1.1 b)
    (hpot_base_range : ∀ b a, pot_base b a ∈ Set.Icc lo hi)
    (hpot_base_grad : ∀ b a₁ a₂,
      |pot_base b a₂ - pot_base b a₁| ≤ (2 * (max L₀ 1) + 1 : ℝ) * (M_n : ℝ)) :
    ColorSurgeryPiece G β K M_n D_n d L₀ lo hi A col baseEdgeCol potTarget := by
  classical
  let graph := colorSubdivGraph d pairA pairB hm
  let hom := colorSubdivHom d pairA pairB hm hom_base w hw
  have hdeg_inlB a (ha : bicol_base a = false) :
      graph.degree (Sum.inl a) = (Finset.univ.filter fun i : Fin d ↦ a ∈ need false i).card :=
    colorSubdivGraph_degree_inl d hd pairA pairB pairA hm color (need false)
      (fun p ↦ gadLeft d (m p)) a (fun p z ↦ ⟨fun h ↦ h.elim id fun ⟨ha', _⟩ ↦
        absurd (ha.symm.trans ((congrArg bicol_base ha').trans (hbB p))) Bool.false_ne_true,
        Or.inl⟩) pairA_mem hinjA (fun i hi ↦ hsurjA a i hi)
  have hdeg_inlW b (hb : bicol_base b = true) :
      graph.degree (Sum.inl b) = (Finset.univ.filter fun i : Fin d ↦ b ∈ need true i).card :=
    colorSubdivGraph_degree_inl d hd pairA pairB pairB hm color (need true)
      (fun p ↦ gadRight d (m p)) b (fun p z ↦ ⟨fun h ↦ h.elim (fun ⟨hb', _⟩ ↦
        absurd ((hbA p).symm.trans ((congrArg bicol_base hb').symm.trans hb)) Bool.false_ne_true)
        id, Or.inr⟩) pairB_mem hinjB (fun i hi ↦ hsurjB b i hi)
  refine {
    Vert := ColorSubdivVert (↥A ⊕ Fin k) d numPairs m
    fintypeVert := inferInstance, decEqVert := inferInstance
    graph := graph, decRelGraph := inferInstance
    port := fun s ↦ Sum.inl (Sum.inl s), port_inj := fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)
    deg_port := fun s ↦ by
      have hcard (b : Bool) (hb : bicol_base (Sum.inl s) = b) :
          (Finset.univ.filter fun i : Fin d ↦ Sum.inl s ∈ need b i).card = d - 1 := by
        rw [show (Finset.univ.filter fun i : Fin d ↦ Sum.inl s ∈ need b i) =
            Finset.univ.erase (stubBaseColor baseEdgeCol s) by
              ext i; simp [hneed_port s b i, hb, ne_comm],
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      cases hcs : bicol_base (Sum.inl s) <;> first
        | exact (hdeg_inlB _ hcs).trans (hcard false hcs)
        | exact (hdeg_inlW _ hcs).trans (hcard true hcs)
    deg_other := by
      rintro ((s | e) | ⟨p, z⟩) hu
      · exact absurd rfl (hu s)
      · have hcard (b : Bool) (hb : extraCol = b) :
            (Finset.univ.filter fun i : Fin d ↦ Sum.inr e ∈ need b i).card = d := by
          rw [show (Finset.univ.filter fun i : Fin d ↦ Sum.inr e ∈ need b i) = Finset.univ by
            ext i; simp [hneed_extra e b i, hb], Finset.card_univ, Fintype.card_fin]
        cases hex : extraCol <;> first
          | exact (hdeg_inlB _ ((hb_extra e).trans hex)).trans (hcard false hex)
          | exact (hdeg_inlW _ ((hb_extra e).trans hex)).trans (hcard true hex)
      · exact colorSubdivGraph_degree_inr d hd pairA pairB hm p z
    reach_port := by
      have hgad : ∀ (p : Fin numPairs) (z : GadVert d (m p)),
          graph.Reachable (Sum.inl (pairA p)) (Sum.inr ⟨p, z⟩) ∧
          graph.Reachable (Sum.inl (pairB p)) (Sum.inr ⟨p, z⟩) := fun p z ↦ by
        let f : gadGraph d (m p) (hm p) →g graph :=
          ⟨fun z' ↦ Sum.inr ⟨p, z'⟩, fun h ↦ ⟨rfl, h⟩⟩
        obtain ⟨wL⟩ := gadGraph_connected (by omega : 2 ≤ d) (hm p) (gadLeft d (m p)) z
        obtain ⟨wR⟩ := gadGraph_connected (by omega : 2 ≤ d) (hm p) (gadRight d (m p)) z
        have hA : graph.Adj (Sum.inl (pairA p)) (Sum.inr ⟨p, gadLeft d (m p)⟩) :=
          Or.inl ⟨rfl, rfl⟩
        have hB : graph.Adj (Sum.inl (pairB p)) (Sum.inr ⟨p, gadRight d (m p)⟩) :=
          Or.inr ⟨rfl, rfl⟩
        exact ⟨hA.reachable.trans ⟨wL.map f⟩, hB.reachable.trans ⟨wR.map f⟩⟩
      have hpair : ∀ p : Fin numPairs,
          graph.Reachable (Sum.inl (pairA p)) (Sum.inl (pairB p)) := fun p ↦
        (hgad p (gadLeft d (m p))).1.trans (hgad p (gadLeft d (m p))).2.symm
      rintro ((s | e) | ⟨p, z⟩)
      · exact ⟨s, SimpleGraph.Reachable.refl _⟩
      · let i0 : Fin d := ⟨0, by omega⟩
        cases hex : extraCol
        · obtain ⟨p, hp, _⟩ := hsurjA (Sum.inr e) i0 ((hneed_extra e false i0).mpr hex)
          rcases hb : pairB p with s | e'
          · exact ⟨s, by rw [← hb, ← hp]; exact (hpair p).symm⟩
          · exact absurd ((hb ▸ hbB p).symm.trans ((hb_extra e').trans hex)) Bool.false_ne_true.symm
        · obtain ⟨p, hp, _⟩ := hsurjB (Sum.inr e) i0 ((hneed_extra e true i0).mpr hex)
          rcases ha : pairA p with s | e'
          · exact ⟨s, by rw [← ha, ← hp]; exact hpair p⟩
          · exact absurd ((ha ▸ hbA p).symm.trans ((hb_extra e').trans hex)) Bool.false_ne_true
      · cases hex : extraCol
        · rcases hb : pairB p with s | e'
          · exact ⟨s, by rw [← hb]; exact (hgad p z).2⟩
          · exact absurd ((hb ▸ hbB p).symm.trans ((hb_extra e').trans hex)) Bool.false_ne_true.symm
        · rcases ha : pairA p with s | e'
          · exact ⟨s, by rw [← ha]; exact (hgad p z).1⟩
          · exact absurd ((ha ▸ hbA p).symm.trans ((hb_extra e').trans hex)) Bool.false_ne_true
    hom := hom, hom_port := hport_hom
    bicol := fun u ↦ col (hom u), bicol_proper := fun _ _ huv ↦ hcol _ _ (hom.map_rel huv)
    bicol_eq_col_hom := fun _ ↦ rfl, edgeCol := colorSubdivEdgeCol d pairA pairB color hm
    edgeCol_proper := isProperEdgeColoring_colorSubdivEdgeCol d pairA pairB color hm
      bicol_base hbA hbB hinjA hinjB
    edgeCol_port_ne := fun s v h ↦ by
      rcases v with _ | ⟨p, z⟩; · exact False.elim h
      change color p ≠ stubBaseColor baseEdgeCol s
      rcases h with ⟨hp, _⟩ | ⟨hp, _⟩
      exacts [((hneed_port s false _).mp (hp ▸ pairA_mem p)).2.symm,
        ((hneed_port s true _).mp (hp ▸ pairB_mem p)).2.symm]
    pot := fun b ↦ colorSubdivPot d pairA pairB m (pot_base b)
    pot_range := fun b u ↦ colorSubdivPot_mem_Icc d pairA pairB m (hpot_base_range b) u
    pot_port := hpot_base_port
    pot_grad := fun b u v huv ↦ abs_colorSubdivPot_sub_le d pairA pairB hm (pot_base b) (fun p ↦ by
      have hden : (0 : ℝ) < ((2 * m p + 3 : ℕ) : ℝ) := by positivity
      have h23 : (2 * (max L₀ 1) + 1 : ℝ) ≤ ((2 * m p + 3 : ℕ) : ℝ) := by
        exact_mod_cast (by have := hm_geL p; omega : 2 * max L₀ 1 + 1 ≤ 2 * m p + 3)
      rw [div_le_iff₀ hden]
      have hgrad := hpot_base_grad b (pairA p) (pairB p)
      nlinarith [show (0 : ℝ) ≤ (M_n : ℝ) by positivity]) huv
    card_le := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin,
        Fintype.card_sigma]
      exact colorSubdivVert_card_le hk_le hnp hm_le }

theorem exists_colorSurgeryPiece {V : Type u₁} {ι : Type u₂} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {β : ι → V × V → ℚ} {K M_n D_n d L₀ : ℕ} {col : V → Bool}
    {baseEdgeCol : G.EdgeLabeling (Fin d)} (lo hi : ℝ) (hd : 3 ≤ d)
    (_hdeg : ∀ u, G.degree u = d) (hconn : G.Connected)
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v) (_hbase : G.IsProperEdgeColoring baseEdgeCol)
    (A : Finset (CopyStub G β K M_n D_n))
    (hα_sum : ∀ i : Fin d, ∑ s ∈ A, bipartiteColorCirc G col baseEdgeCol i (s.1.1.1, s.1.2) = 0)
    (potTarget : BoxVert V ι K M_n D_n → ι → ℝ)
    (hpot_range : ∀ s ∈ A, ∀ b, potTarget s.1.1 b ∈ Set.Icc lo hi)
    (hpot_grad : ∀ s₁ ∈ A, ∀ s₂ ∈ A, ∀ b,
      |potTarget s₂.1.1 b - potTarget s₁.1.1 b| ≤ (2 * (max L₀ 1) + 1 : ℝ) * (M_n : ℝ)) :
    Nonempty (ColorSurgeryPiece G β K M_n D_n d L₀ lo hi A col baseEdgeCol potTarget) := by
  classical
  by_cases hAne : A.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hAne
    have hs₀_col : col s₀.1.1.1 ≠ col s₀.1.2 := hcol _ _ (isCopyStub_iff.mp s₀.2).1
    have hv_col (b : Bool) : col (if col s₀.1.1.1 = b then s₀.1.1.1 else s₀.1.2) = b := by
      split_ifs with h; · exact h
      · cases b <;> cases h1 : col s₀.1.1.1 <;> cases h2 : col s₀.1.2 <;>
          first | rfl | exact absurd h1 h | exact absurd (h1.trans h2.symm) hs₀_col
    obtain ⟨k, extraCol, hk_le, _, hbal⟩ := deficit_balance hd col hcol baseEdgeCol A hα_sum
    let c : ↥A → Fin d := stubBaseColor baseEdgeCol
    let BaseVert := ↥A ⊕ Fin k
    let bicol_base : BaseVert → Bool := Sum.elim (fun s ↦ col s.1.1.2) (fun _ ↦ extraCol)
    let hom_base : BaseVert → V :=
      Sum.elim (fun s ↦ s.1.1.2) (fun _ ↦ if col s₀.1.1.1 = extraCol then s₀.1.1.1 else s₀.1.2)
    have hb_eq a : bicol_base a = col (hom_base a) := by
      rcases a with s | _; exacts [rfl, (hv_col extraCol).symm]
    let need (b : Bool) (i : Fin d) : Finset BaseVert := Finset.univ.filter fun a ↦
      bicol_base a = b ∧ match a with | Sum.inl s => c s ≠ i | Sum.inr _ => True
    have hcard_split (b : Bool) (i : Fin d) : (need b i).card =
        (Finset.univ.filter fun s : ↥A ↦ col s.1.1.2 = b ∧ c s ≠ i).card +
          (if extraCol = b then k else 0) := by
      rw [Finset.card_filter, Fintype.sum_sum_type, Finset.card_filter]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ ↦ ?_) ?_
      · by_cases hsb : col s.1.1.2 = b ∧ c s ≠ i <;> simp [bicol_base, hsb]
      · by_cases hb : extraCol = b <;> simp [bicol_base, hb]
    have hcard_need i : (need false i).card = (need true i).card := by
      rw [hcard_split false i, hcard_split true i]; exact hbal i
    let eqB (i : Fin d) : ↥(need false i) ≃ Fin (need false i).card :=
      Finset.equivFin (need false i)
    let eqW (i : Fin d) : ↥(need true i) ≃ Fin (need false i).card :=
      (Finset.equivFin (need true i)).trans (finCongr (hcard_need i).symm)
    let PairIdx := Σ i : Fin d, Fin (need false i).card
    let numPairs := Fintype.card PairIdx
    let eqP : Fin numPairs ≃ PairIdx := (Fintype.equivFin PairIdx).symm
    let color (p : Fin numPairs) : Fin d := (eqP p).1
    let pairA (p : Fin numPairs) : BaseVert := ((eqB (eqP p).1).symm (eqP p).2).1
    let pairB (p : Fin numPairs) : BaseVert := ((eqW (eqP p).1).symm (eqP p).2).1
    have pairA_mem p : pairA p ∈ need false (color p) := ((eqB (eqP p).1).symm (eqP p).2).2
    have pairB_mem p : pairB p ∈ need true (color p) := ((eqW (eqP p).1).symm (eqP p).2).2
    have hbA p : bicol_base (pairA p) = false := (Finset.mem_filter.mp (pairA_mem p)).2.1
    have hbB p : bicol_base (pairB p) = true := (Finset.mem_filter.mp (pairB_mem p)).2.1
    have hinjS (b : Bool) (eqS : ∀ i, ↥(need b i) ≃ Fin (need false i).card) :
        ∀ p₁ p₂, ((eqS (eqP p₁).1).symm (eqP p₁).2).1 =
          ((eqS (eqP p₂).1).symm (eqP p₂).2).1 → color p₁ = color p₂ → p₁ = p₂ := by
      intro p₁ p₂ ha hc; apply eqP.injective
      rcases h1 : eqP p₁ with ⟨i₁, t₁⟩; rcases h2 : eqP p₂ with ⟨i₂, t₂⟩
      obtain rfl : i₁ = i₂ := by dsimp [color] at hc; rwa [h1, h2] at hc
      exact Sigma.ext rfl (heq_of_eq ((eqS i₁).symm.injective (Subtype.ext
        (by rwa [h1, h2] at ha))))
    have hsurjS (b : Bool) (eqS : ∀ i, ↥(need b i) ≃ Fin (need false i).card)
        (a : BaseVert) (i : Fin d) (ha : a ∈ need b i) :
        ∃ p, ((eqS (eqP p).1).symm (eqP p).2).1 = a ∧ color p = i :=
      ⟨eqP.symm ⟨i, eqS i ⟨a, ha⟩⟩,
        ⟨by rw [eqP.apply_symm_apply, (eqS i).symm_apply_apply],
         by dsimp [color]; rw [eqP.apply_symm_apply]⟩⟩
    choose m' w hm'_ge hm'_le hw' using fun p : Fin numPairs ↦
      exists_bipartite_oddWalk_boundedLen hconn col hcol (max L₀ 1 + 1)
        (u := hom_base (pairA p)) (v := hom_base (pairB p))
        (by rw [← hb_eq, ← hb_eq, hbA p, hbB p]; exact Bool.false_ne_true)
    let m (p : Fin numPairs) : ℕ := m' p - 1
    have hm p : 1 ≤ m p := by have := hm'_ge p; dsimp [m]; omega
    have hm_geL p : max L₀ 1 ≤ m p := by have := hm'_ge p; dsimp [m]; omega
    have hm_le p : m p ≤ (1 + Fintype.card V) * max L₀ 1 := by
      have := hm'_le p; have := le_max_right L₀ 1
      nlinarith [show m p ≤ max L₀ 1 + Fintype.card V by dsimp [m]; omega]
    have hw p : (w p).length = 2 * m p + 3 := by
      have := hm'_ge p; have := hw' p; dsimp [m]; omega
    have hnumPairs : numPairs ≤ (d - 1) * A.card := by
      have h2 : 2 * numPairs = A.card * (d - 1) + d * k := calc
        2 * numPairs = ∑ i : Fin d, ((need false i).card + (need true i).card) := by
            simp only [numPairs, PairIdx, Fintype.card_sigma, Fintype.card_fin]
            rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ hcard_need i]; ring
        _ = (∑ i : Fin d, ∑ s : ↥A, ((if col s.1.1.2 = false ∧ c s ≠ i then 1 else 0) +
                (if col s.1.1.2 = true ∧ c s ≠ i then 1 else 0))) + d * k := by
            simp_rw [hcard_split, Finset.card_filter, Finset.sum_add_distrib]
            rw [add_add_add_comm]
            refine congrArg₂ (· + ·) ?_ (by cases extraCol <;> simp [Finset.sum_const])
            rw [← Finset.sum_add_distrib]
        _ = (∑ s : ↥A, ∑ i : Fin d, (if c s ≠ i then 1 else 0)) + d * k := by
            congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ ↦
              Finset.sum_congr rfl fun i _ ↦ by cases col s.1.1.2 <;> simp
        _ = A.card * (d - 1) + d * k := by
            have hs (s : ↥A) : ∑ i : Fin d, (if c s ≠ i then 1 else 0) = d - 1 := by
              rw [← Finset.card_filter,
                show Finset.univ.filter (fun i : Fin d ↦ c s ≠ i) = Finset.univ.erase (c s) by
                  ext i; simp [ne_comm],
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            simp_rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      rw [Nat.mul_comm A.card (d - 1)] at h2; omega
    let pot_base (b : ι) : BaseVert → ℝ :=
      Sum.elim (fun s ↦ potTarget s.1.1.1 b) (fun _ ↦ potTarget s₀.1.1 b)
    exact ⟨colorSubdivPiece hd hcol A baseEdgeCol potTarget hk_le extraCol bicol_base hom_base
      (fun _ ↦ rfl) need (fun s b i ↦ by simp [need, bicol_base, c])
      (fun e b i ↦ by simp [need, bicol_base]) (fun _ ↦ rfl) hnumPairs color pairA pairB
      pairA_mem pairB_mem hbA hbB (hinjS false eqB) (hinjS true eqW) (hsurjS false eqB)
      (hsurjS true eqW) m hm hm_geL hm_le w hw pot_base (fun _ _ ↦ rfl)
      (by rintro b (s | _); exacts [hpot_range s.1 s.2 b, hpot_range s₀ hs₀ b])
      (by rintro b (s₁ | _) (s₂ | _)
          exacts [hpot_grad s₁.1 s₁.2 s₂.1 s₂.2 b, hpot_grad s₁.1 s₁.2 s₀ hs₀ b,
            hpot_grad s₀ hs₀ s₂.1 s₂.2 b, hpot_grad s₀ hs₀ s₀ hs₀ b])⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne; subst hAne
    let e (s : ↥(∅ : Finset (CopyStub G β K M_n D_n))) : False := Finset.notMem_empty s.1 s.2
    refine ⟨{
      Vert := PEmpty.{max u₁ u₂ + 1}, fintypeVert := inferInstance, decEqVert := inferInstance
      graph := ⊥, decRelGraph := inferInstance, port := fun s ↦ (e s).elim
      port_inj := fun s ↦ (e s).elim, deg_port := fun s ↦ (e s).elim
      deg_other := fun u _ ↦ u.elim, reach_port := fun u ↦ u.elim,
      hom := ⟨PEmpty.elim, fun {u} ↦ u.elim⟩
      hom_port := fun s ↦ (e s).elim, bicol := PEmpty.elim, bicol_proper := fun u ↦ u.elim
      bicol_eq_col_hom := fun u ↦ u.elim, edgeCol_proper := SimpleGraph.isProperEdgeColoring_bot _
      edgeCol := SimpleGraph.EdgeLabeling.mk (fun u ↦ u.elim) (fun u ↦ u.elim)
      edgeCol_port_ne := fun s ↦ (e s).elim, pot := fun _ ↦ PEmpty.elim
      pot_range := fun _ u ↦ u.elim, pot_port := fun _ s ↦ (e s).elim
      pot_grad := fun _ u ↦ u.elim, card_le := by simp [Fintype.card_eq_zero] }⟩

end ColorSurgeryConstruction

end Papers.arxiv_2512_17071

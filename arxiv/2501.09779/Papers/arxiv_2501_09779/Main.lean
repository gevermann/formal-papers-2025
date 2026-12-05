module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Haslegrave, "Graphs with given
   automorphism group and large clique number", arXiv:2501.09779,
   https://arxiv.org/abs/2501.09779. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Frucht
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2501_09779.CliqueDouble

import Mathlib.Data.ZMod.Defs

/-!
# Corollary 2, Frucht Consequences, Chromatic / Genus Bounds, and Concrete Witnesses

Formalizes Corollary 2 and its finite-group realization, chromatic-number, and surface-genus
consequences from `main.tex` (John Haslegrave,
*Graphs with given automorphism group and large clique number*, `arXiv:2501.09779`), together
with concrete non-vacuity and sharpness witnesses on `Fin 2`, `Fin 1`, `C_4`, `ZMod 2`, and
`Equiv.Perm (Fin 3)`. (The arbitrary-cardinality group and graph extension is formalized in
`Papers.arxiv_2501_09779.ArbitraryGroup`.)

## Main declarations

- `Papers.arxiv_2501_09779.pathSixChord`: the 6-vertex path `P_6` with chord `{1, 3}`, used
  in Corollary 2 for the `|V| ≤ 1` case.
- `Papers.arxiv_2501_09779.pathSixChordIsoRigidSix`: explicit graph isomorphism between
  `pathSixChord` and `SimpleGraph.rigidSixGraph`.
- `Papers.arxiv_2501_09779.pathSixChord_connected`,
  `Papers.arxiv_2501_09779.pathSixChord_ne_top`,
  `Papers.arxiv_2501_09779.pathSixChord_aut_subsingleton`: connectivity, non-completeness,
  and asymmetry of `pathSixChord`.
- `Papers.arxiv_2501_09779.exists_connected_cliqueNum_ge_and_autEquiv`: **Corollary 2** (finite
  case) realizing `(G ≃g G)` for any finite simple graph `G` (complete or non-complete) by a
  finite connected simple graph of clique number at least `k`.
- `Papers.arxiv_2501_09779.exists_connected_chromatic_and_genus_ge_of_graph`: combined
  chromatic-number and surface-genus lower bounds for arbitrary finite simple graphs `G`.
- `Papers.arxiv_2501_09779.exists_connected_cliqueNum_ge_of_finite_group`,
  `Papers.arxiv_2501_09779.exists_connected_chromatic_and_genus_ge_of_finite_group`: Frucht
  consequence realizing every finite group `Γ` with arbitrarily large clique number, chromatic
  number, combinatorial genus, and closed 2-cell surface embedding genus.
- Concrete witnesses:
  `Papers.arxiv_2501_09779.witness_fin_two_bot_connected_aut`,
  `Papers.arxiv_2501_09779.witness_fin_two_top_aut`,
  `Papers.arxiv_2501_09779.witness_fin_one_top_aut`,
  `Papers.arxiv_2501_09779.witness_cycle_four_chromatic_genus`,
  `Papers.arxiv_2501_09779.witness_zmod_two_chromatic_genus`,
  `Papers.arxiv_2501_09779.witness_perm_fin_three_chromatic_genus`.

## Source correspondence

Anchored to `main.tex`:
- Corollary 2 (line 25, with `P_6 + chord` and `K_nᶜ` proof at line 27):
  `pathSixChord`, `exists_connected_cliqueNum_ge_and_autEquiv`,
  `exists_connected_chromatic_and_genus_ge_of_graph`.
- Frucht & chromatic / genus consequences (abstract line 16, intro line 19, closing line 29):
  `exists_connected_cliqueNum_ge_of_finite_group`,
  `exists_connected_chromatic_and_genus_ge_of_finite_group`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2501_09779

open SimpleGraph

/-! ### 1. Automorphism Conjugation Helper -/

section Helpers

private def autMulEquivOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : (G ≃g G) ≃* (H ≃g H) where
  toFun φ := e.symm.trans (φ.trans e)
  invFun ψ := e.trans (ψ.trans e.symm)
  left_inv φ := RelIso.ext fun x ↦ by simp
  right_inv ψ := RelIso.ext fun y ↦ by simp
  map_mul' φ₁ φ₂ := RelIso.ext fun y ↦ by simp

private def uliftAutMulEquiv {V : Type*} (G : SimpleGraph V) :
    (G ≃g G) ≃*
      (SimpleGraph.comap (Equiv.ulift : ULift V → V) G ≃g
        SimpleGraph.comap (Equiv.ulift : ULift V → V) G) :=
  autMulEquivOfIso
    { toEquiv := Equiv.ulift.symm
      map_rel_iff' := Iff.rfl }

end Helpers

/-! ### 2. The 6-Vertex Asymmetric Non-Complete Seed `P_6 + {1, 3}` -/

section PathSixChord

/-- The 6-vertex graph obtained from the path `0 - 1 - 2 - 3 - 4 - 5` by adding the chord
`{1, 3}` (`arXiv:2501.09779`, Corollary 2 proof, `n = 1` case). -/
@[expose] def pathSixChord : SimpleGraph (Fin 6) :=
  pathGraph 6 ⊔ SimpleGraph.fromRel fun i j : Fin 6 ↦ i = 1 ∧ j = 3

/-- Definitional characterization of `pathSixChord`. -/
lemma pathSixChord_def :
    pathSixChord = pathGraph 6 ⊔ SimpleGraph.fromRel (fun i j : Fin 6 ↦ i = 1 ∧ j = 3) := rfl

/-- Explicit adjacency characterization of `pathSixChord`. -/
@[simp, grind =] theorem pathSixChord_adj (i j : Fin 6) :
    pathSixChord.Adj i j ↔
      (pathGraph 6).Adj i j ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by
  fin_cases i <;> fin_cases j <;> simp [pathSixChord, pathGraph_adj]

/-- Decidable adjacency for `pathSixChord`. -/
instance instDecidableRelPathSixChordAdj : DecidableRel pathSixChord.Adj := fun i j ↦
  decidable_of_iff _ (pathSixChord_adj i j).symm

/-- `pathSixChord` is connected because `pathGraph 6` is connected and
`pathGraph 6 ≤ pathSixChord`. -/
theorem pathSixChord_connected : pathSixChord.Connected :=
  (connected_pathGraph.mpr (by decide : (6 : ℕ) ≠ 0)).mono le_sup_left

/-- `pathSixChord` is not complete: vertices `0` and `5` are non-adjacent. -/
theorem pathSixChord_ne_top : pathSixChord ≠ ⊤ := by
  intro h
  have hadj : pathSixChord.Adj 0 5 := by rw [h]; decide
  have hbad := (pathSixChord_adj 0 5).mp hadj
  revert hbad
  decide

/-- Explicit vertex map sending `pathSixChord` to `SimpleGraph.rigidSixGraph`. -/
@[expose] def pathSixToRigidSixFun : Fin 6 → Fin 6
  | 0 => 5
  | 1 => 1
  | 2 => 0
  | 3 => 2
  | 4 => 3
  | 5 => 4

/-- Inverse vertex map sending `SimpleGraph.rigidSixGraph` to `pathSixChord`. -/
@[expose] def rigidSixToPathSixFun : Fin 6 → Fin 6
  | 0 => 2
  | 1 => 1
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 0

/-- Explicit isomorphism between `pathSixChord` and `SimpleGraph.rigidSixGraph`, identifying
`(1, 2, 3)` as the triangle, `1 - 0` as leaf `5`, and `3 - 4 - 5` as pendant `2 - 3 - 4`. -/
@[expose] def pathSixChordIsoRigidSix : pathSixChord ≃g SimpleGraph.rigidSixGraph where
  toFun := pathSixToRigidSixFun
  invFun := rigidSixToPathSixFun
  left_inv i := by fin_cases i <;> rfl
  right_inv j := by fin_cases j <;> rfl
  map_rel_iff' {i j} := by
    fin_cases i <;> fin_cases j <;> decide

@[simp, grind =] lemma pathSixChordIsoRigidSix_apply (i : Fin 6) :
    pathSixChordIsoRigidSix i = pathSixToRigidSixFun i := rfl

@[simp, grind =] lemma pathSixChordIsoRigidSix_symm_apply (j : Fin 6) :
    pathSixChordIsoRigidSix.symm j = rigidSixToPathSixFun j := rfl

/-- `pathSixChord` has trivial automorphism group (`Subsingleton`). -/
instance instSubsingletonAutPathSixChord : Subsingleton (pathSixChord ≃g pathSixChord) := by
  have e : (pathSixChord ≃g pathSixChord) ≃*
      (SimpleGraph.rigidSixGraph ≃g SimpleGraph.rigidSixGraph) :=
    autMulEquivOfIso pathSixChordIsoRigidSix
  exact e.toEquiv.subsingleton

/-- Explicit theorem asserting `pathSixChord` has trivial (`Subsingleton`) automorphism group. -/
theorem pathSixChord_aut_subsingleton : Subsingleton (pathSixChord ≃g pathSixChord) :=
  instSubsingletonAutPathSixChord

end PathSixChord

/-! ### 3. Corollary 2 and Chromatic / Surface-Genus Consequences for Finite Graphs -/

section FiniteGraphCorollary

/-- Non-complete finite simple graph seed with automorphism group isomorphic to `(G ≃g G)`:
takes `G` itself when `G ≠ ⊤`, `Gᶜ` when `G = ⊤` and `2 ≤ |V|`, and `ULift (Fin 6)` equipped with
`pathSixChord` when `|V| ≤ 1`. -/
private noncomputable def nonCompleteSeed {V : Type u} [Fintype V] (G : SimpleGraph V) :
    Σ W : Type u, Σ _ : Fintype W, { S : SimpleGraph W //
      S ≠ ⊤ ∧ Nonempty ((S ≃g S) ≃* (G ≃g G)) } := by
  classical
  exact if hne : G ≠ ⊤ then
    ⟨V, inferInstance, G, hne, ⟨MulEquiv.refl _⟩⟩
  else
    let htop : G = ⊤ := not_not.mp hne
    if h2 : 2 ≤ Fintype.card V then
      let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h2
      let hcne : Gᶜ ≠ ⊤ := by
        obtain ⟨u, v, huv⟩ := exists_pair_ne V
        exact ne_top_iff_exists_not_adj.mpr ⟨u, v, huv, by simp [htop]⟩
      ⟨V, inferInstance, Gᶜ, hcne, ⟨(complAutMulEquiv G).symm⟩⟩
    else
      let W : Type u := ULift.{u} (Fin 6)
      let S : SimpleGraph W := SimpleGraph.comap Equiv.ulift pathSixChord
      let hsne : S ≠ ⊤ := ne_top_iff_exists_not_adj.mpr
        ⟨⟨0⟩, ⟨5⟩, (fun h ↦ by cases congrArg ULift.down h), by
          have hbad : ¬ pathSixChord.Adj 0 5 := by decide
          exact hbad⟩
      let _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      let _ : Subsingleton (G ≃g G) :=
        ⟨fun φ₁ φ₂ ↦ RelIso.ext fun x ↦ Subsingleton.elim _ _⟩
      let _ : Subsingleton (S ≃g S) := (uliftAutMulEquiv pathSixChord).symm.toEquiv.subsingleton
      ⟨W, inferInstance, S, hsne, ⟨MulEquiv.ofBijective (1 : (S ≃g S) →* (G ≃g G))
        ⟨fun φ₁ φ₂ _ ↦ Subsingleton.elim φ₁ φ₂, fun ψ ↦ ⟨1, Subsingleton.elim _ _⟩⟩⟩⟩

/-- **Corollary 2 (`arXiv:2501.09779`, line 25, finite case)** together with chromatic and
combinatorial / closed 2-cell surface-genus consequences: for any finite simple graph
`G : SimpleGraph V` and any `k : ℕ`, there exists a finite connected simple graph `H` (in the same
universe) with `(H ≃g H) ≃* (G ≃g G)` and all of `cliqueNum ≥ k`, `chromaticNumber ≥ k`,
`graphGenus ≥ k`, `orientableGenus ≥ k`, `nonorientableGenus ≥ k`, and `Φ.genus ≥ k` for every
closed 2-cell surface embedding `Φ`. -/
theorem exists_connected_chromatic_and_genus_ge_of_graph {V : Type u} [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W),
      H.Connected ∧ k ≤ H.cliqueNum ∧ (k : ℕ∞) ≤ H.chromaticNumber ∧
        k ≤ H.graphGenus ∧ (∀ Φ : H.SurfaceEmbedding.{u, 0}, k ≤ Φ.genus) ∧
        (k : ℕ∞) ≤ H.orientableGenus ∧ (k : ℕ∞) ≤ H.nonorientableGenus ∧
        Nonempty ((H ≃g H) ≃* (G ≃g G)) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨W₀, instW₀, S, hSne, ⟨isoS⟩⟩ := nonCompleteSeed G
  obtain ⟨t, hconn, _, hclique, hchrom, _, hgraphGenus, hsurf, horient, hnonorient, ⟨isoH⟩⟩ :=
    exists_iteratedCliqueDouble_all_ge hSne k
  exact ⟨iteratedCliqueDoubleVert W₀ t, inferInstance, iteratedCliqueDouble S t,
    hconn, hclique, hchrom, hgraphGenus, hsurf, horient, hnonorient, ⟨isoH.trans isoS⟩⟩

/-- **Corollary 2 (`arXiv:2501.09779`, line 25, finite clique-number statement)**:
for every finite simple graph `G` and `k : ℕ`, there exists a finite connected simple graph `H`
with `(H ≃g H) ≃* (G ≃g G)` and `k ≤ H.cliqueNum`. -/
theorem exists_connected_cliqueNum_ge_and_autEquiv {V : Type u} [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W),
      H.Connected ∧ k ≤ H.cliqueNum ∧ Nonempty ((H ≃g H) ≃* (G ≃g G)) := by
  obtain ⟨W, instW, H, hconn, hclique, _, _, _, _, _, hiso⟩ :=
    exists_connected_chromatic_and_genus_ge_of_graph G k
  exact ⟨W, instW, H, hconn, hclique, hiso⟩

end FiniteGraphCorollary

/-! ### 4. Frucht's Theorem Consequences for Arbitrary Finite Groups -/

section FiniteGroupConsequences

private lemma fruchtGraph_ne_top (Γ : Type u) [Group Γ] :
    fruchtGraph Γ ≠ ⊤ := by
  intro htop
  have hbad : (fruchtGraph Γ).Adj (.anchor 0) (.tail 1 ⟨0, by decide⟩) := by
    rw [htop]
    simp
  rw [fruchtGraph_adj_anchor_tail] at hbad
  have : (0 : Fin 5) = 1 := hbad.1
  exact absurd this (by decide)

/-- **Main Finite-Group Result (`arXiv:2501.09779`, abstract, intro, and closing paragraph)**:
every finite group `Γ : Type u` is isomorphic to `(H ≃g H)` for a finite connected simple graph
`H` with `cliqueNum ≥ k`, `chromaticNumber ≥ k`, `graphGenus ≥ k`, `orientableGenus ≥ k`,
`nonorientableGenus ≥ k`, and `Φ.genus ≥ k` for every closed 2-cell surface embedding `Φ`. -/
theorem exists_connected_chromatic_and_genus_ge_of_finite_group (Γ : Type u) [Group Γ]
    [Finite Γ] (k : ℕ) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W),
      H.Connected ∧ k ≤ H.cliqueNum ∧ (k : ℕ∞) ≤ H.chromaticNumber ∧
        k ≤ H.graphGenus ∧ (∀ Φ : H.SurfaceEmbedding.{u, 0}, k ≤ Φ.genus) ∧
        (k : ℕ∞) ≤ H.orientableGenus ∧ (k : ℕ∞) ≤ H.nonorientableGenus ∧
        Nonempty (Γ ≃* (H ≃g H)) := by
  have _ : Fintype Γ := Fintype.ofFinite Γ
  have hne : fruchtGraph Γ ≠ ⊤ := fruchtGraph_ne_top Γ
  obtain ⟨t, hconn, _, hclique, hchrom, _, hgraphGenus, hsurf, horient, hnonorient, ⟨isoH⟩⟩ :=
    exists_iteratedCliqueDouble_all_ge hne k
  exact ⟨iteratedCliqueDoubleVert (FruchtVertex Γ) t, inferInstance,
    iteratedCliqueDouble (fruchtGraph Γ) t, hconn, hclique, hchrom, hgraphGenus, hsurf,
    horient, hnonorient, ⟨(fruchtLeftMulIso Γ).trans isoH.symm⟩⟩

/-- **Finite-Group Clique-Number Statement (`arXiv:2501.09779`, line 29)**:
every finite group `Γ` is isomorphic to the automorphism group of a finite connected simple graph
`H` with `k ≤ H.cliqueNum`. -/
theorem exists_connected_cliqueNum_ge_of_finite_group (Γ : Type u) [Group Γ] [Finite Γ]
    (k : ℕ) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W),
      H.Connected ∧ k ≤ H.cliqueNum ∧ Nonempty (Γ ≃* (H ≃g H)) := by
  obtain ⟨W, instW, H, hconn, hclique, _, _, _, _, _, hiso⟩ :=
    exists_connected_chromatic_and_genus_ge_of_finite_group Γ k
  exact ⟨W, instW, H, hconn, hclique, hiso⟩

end FiniteGroupConsequences

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Concrete Proposition 1 witness on `⊥ : SimpleGraph (Fin 2)` (the unique non-complete graph
on `2` vertices, where `cliqueDouble (⊥ : SimpleGraph (Fin 2))` is the `4`-vertex path `P_4`):
its clique number jumps from `1` to `2`, it is connected and non-complete, and its automorphism
group is isomorphic to `(⊥ : SimpleGraph (Fin 2)) ≃g (⊥ : SimpleGraph (Fin 2))`. -/
theorem witness_fin_two_bot_connected_aut :
    let G : SimpleGraph (Fin 2) := ⊥
    G ≠ ⊤ ∧ (cliqueDouble G).Connected ∧ cliqueDouble G ≠ ⊤ ∧
      G.cliqueNum < (cliqueDouble G).cliqueNum ∧
      Nonempty ((cliqueDouble G ≃g cliqueDouble G) ≃* (G ≃g G)) := by
  have hne : (⊥ : SimpleGraph (Fin 2)) ≠ ⊤ := fun h ↦ by
    have : (⊥ : SimpleGraph (Fin 2)).Adj 0 1 := by rw [h]; decide
    exact this
  obtain ⟨hconn, hne', hlt, _, hiso⟩ := proposition_one hne
  exact ⟨hne, hconn, hne', hlt, hiso⟩

/-- Concrete Corollary 2 witness on `K_2 = (⊤ : SimpleGraph (Fin 2))`, exercising the
complement `K_2ᶜ = ⊥` branch (`n ≥ 2`). -/
theorem witness_fin_two_top_aut (k : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      H.Connected ∧ k ≤ H.cliqueNum ∧
        Nonempty ((H ≃g H) ≃* ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2)))) :=
  exists_connected_cliqueNum_ge_and_autEquiv (⊤ : SimpleGraph (Fin 2)) k

/-- Concrete Corollary 2 witness on `K_1 = (⊤ : SimpleGraph (Fin 1))`, exercising the rigid
`pathSixChord` (`P_6 + {1, 3}`) branch (`n = 1`). -/
theorem witness_fin_one_top_aut (k : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      H.Connected ∧ k ≤ H.cliqueNum ∧
        Nonempty ((H ≃g H) ≃* ((⊤ : SimpleGraph (Fin 1)) ≃g (⊤ : SimpleGraph (Fin 1)))) :=
  exists_connected_cliqueNum_ge_and_autEquiv (⊤ : SimpleGraph (Fin 1)) k

/-- Concrete witness on the `4`-cycle `cycleGraph 4` (`C_4 ≠ ⊤`), realizing dihedral automorphism
group `(cycleGraph 4 ≃g cycleGraph 4)` with clique number, chromatic number, and genus `≥ 3`. -/
theorem witness_cycle_four_chromatic_genus :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      H.Connected ∧ 3 ≤ H.cliqueNum ∧ (3 : ℕ∞) ≤ H.chromaticNumber ∧ 3 ≤ H.graphGenus ∧
        (∀ Φ : H.SurfaceEmbedding.{0, 0}, 3 ≤ Φ.genus) ∧
        (3 : ℕ∞) ≤ H.orientableGenus ∧ (3 : ℕ∞) ≤ H.nonorientableGenus ∧
        Nonempty ((H ≃g H) ≃* (cycleGraph 4 ≃g cycleGraph 4)) :=
  exists_connected_chromatic_and_genus_ge_of_graph (cycleGraph 4) 3

/-- Concrete finite abelian group witness `ZMod 2` realized with clique number, chromatic number,
and surface genus at least `3`. -/
theorem witness_zmod_two_chromatic_genus :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      H.Connected ∧ 3 ≤ H.cliqueNum ∧ (3 : ℕ∞) ≤ H.chromaticNumber ∧ 3 ≤ H.graphGenus ∧
        (∀ Φ : H.SurfaceEmbedding.{0, 0}, 3 ≤ Φ.genus) ∧
        (3 : ℕ∞) ≤ H.orientableGenus ∧ (3 : ℕ∞) ≤ H.nonorientableGenus ∧
        Nonempty (Multiplicative (ZMod 2) ≃* (H ≃g H)) :=
  exists_connected_chromatic_and_genus_ge_of_finite_group (Multiplicative (ZMod 2)) 3

/-- Concrete non-abelian finite group witness `S_3 = Equiv.Perm (Fin 3)` realized with clique
number, chromatic number, and surface genus at least `4`. -/
theorem witness_perm_fin_three_chromatic_genus :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      H.Connected ∧ 4 ≤ H.cliqueNum ∧ (4 : ℕ∞) ≤ H.chromaticNumber ∧ 4 ≤ H.graphGenus ∧
        (∀ Φ : H.SurfaceEmbedding.{0, 0}, 4 ≤ Φ.genus) ∧
        (4 : ℕ∞) ≤ H.orientableGenus ∧ (4 : ℕ∞) ≤ H.nonorientableGenus ∧
        Nonempty (Equiv.Perm (Fin 3) ≃* (H ≃g H)) :=
  exists_connected_chromatic_and_genus_ge_of_finite_group (Equiv.Perm (Fin 3)) 4

end ConcreteWitnesses

end Papers.arxiv_2501_09779

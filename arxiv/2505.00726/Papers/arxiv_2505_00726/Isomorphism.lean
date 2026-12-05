module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songpon Sriwongsa, "Non-commuting graphs of
   projective spaces over central quotients of Lie algebras", arXiv:2505.00726,
   https://arxiv.org/abs/2505.00726. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Sl2Abelian
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Papers.arxiv_2505_00726.Defs
public import Papers.arxiv_2505_00726.Basic
public import TauCeti.Algebra.Lie.Heisenberg.Basic

/-!
# CT Lie Algebras, AC Lie Algebras, and Isomorphism Invariants of Non-Commuting Graphs

Characterization of CT and AC Lie algebras via complete multipartiteness of $\Gamma_L$,
direct indecomposability, Heisenberg and $\mathfrak{gl}_n(\mathbb{C})$ examples, equality of
chromatic and clique numbers for AC Lie algebras, and cardinality invariance over finite fields.

## Main declarations

- `Papers.arxiv_2505_00726.isCTLieAlgebra_iff_isCompleteMultipartite`: Theorem 3.4.
- `Papers.arxiv_2505_00726.IsDirectlyIndecomposableLieAlgebra` and
  `Papers.arxiv_2505_00726.isCTLieAlgebra_and_directlyIndecomposable_of_iso`: Corollary 3.5.
- `Papers.arxiv_2505_00726.isACLieAlgebra_heisenberg` and
  `Papers.arxiv_2505_00726.not_isCTLieAlgebra_heisenberg`: Example 3.11.
- `Papers.arxiv_2505_00726.tfae_isACLieAlgebra`: Lemma 3.12.
- `Papers.arxiv_2505_00726.isACLieAlgebra_gl_fin_two`,
  `Papers.arxiv_2505_00726.not_isACLieAlgebra_gl_fin_of_two_lt`,
  `Papers.arxiv_2505_00726.isACLieAlgebra_gl_fin_one`, and
  `Papers.arxiv_2505_00726.isACLieAlgebra_gl_fin_zero`: Proposition 3.13 and
  low-rank boundary cases.
- `Papers.arxiv_2505_00726.isACLieAlgebra_iff_isCompleteMultipartite_centralizer`: Theorem 3.14.
- `Papers.arxiv_2505_00726.chromaticNumber_eq_cliqueNumber_of_isAC`: Theorem 3.15.
- `Papers.arxiv_2505_00726.natCard_eq_iff_natCard_center_eq_of_iso`: Theorem 3.18.

## Source correspondence

- `main.tex` (`arXiv:2505.00726`), Subsection `\ref{CT}` (Theorem
  `\label{CTcomp}`, Corollary `\label{graphCT}`), Subsection 3.2 (Example 3.11, Lemma
  `\label{eqdefac}`, Proposition `\label{glnAC}`, Theorem `\label{ACcomp}`), and Subsection 3.3
  (Theorem 3.15, Theorem 3.18).
-/

public section

namespace Papers.arxiv_2505_00726

open Projectivization

section CTLieAlgebras

section CompleteMultipartiteChar

variable (K : Type*) (L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- Theorem 3.4: a Lie algebra $L$ with trivial center $Z(L) = 0$ is
commutative transitive (CT) if and only if $\Gamma_L$ is a complete multipartite graph. -/
theorem isCTLieAlgebra_iff_isCompleteMultipartite (hZ : LieAlgebra.center K L = ⊥) :
    IsCTLieAlgebra L ↔ (nonCommutingGraph K L).IsCompleteMultipartite := by
  have hmemZ : ∀ x : L, x ∈ LieAlgebra.center K L ↔ x = 0 := by
    intro x
    rw [hZ, LieSubmodule.mem_bot]
  constructor
  · intro hCT
    refine ⟨fun u v w huv hvw hadj ↦ ?_⟩
    rw [nonCommutingGraph_adj] at huv hvw hadj
    push Not at huv hvw
    have hu0 : liftQuotVertex K L u ≠ 0 := by
      intro h0
      exact liftQuotVertex_notMem_center K L u ((hmemZ _).mpr h0)
    have hv0 : liftQuotVertex K L v ≠ 0 := by
      intro h0
      exact liftQuotVertex_notMem_center K L v ((hmemZ _).mpr h0)
    have hw0 : liftQuotVertex K L w ≠ 0 := by
      intro h0
      exact liftQuotVertex_notMem_center K L w ((hmemZ _).mpr h0)
    exact hadj ((isCTLieAlgebra_iff L).mp hCT _ _ _ hu0 hv0 hw0 huv hvw)
  · intro hCM
    rw [isCTLieAlgebra_iff]
    intro x y z hx0 hy0 hz0 hxy hyz
    have hxZ : x ∉ LieAlgebra.center K L := fun hx ↦ hx0 ((hmemZ x).mp hx)
    have hyZ : y ∉ LieAlgebra.center K L := fun hy ↦ hy0 ((hmemZ y).mp hy)
    have hzZ : z ∉ LieAlgebra.center K L := fun hz ↦ hz0 ((hmemZ z).mp hz)
    have huv : ¬ (nonCommutingGraph K L).Adj
        (nonCommutingVertex K L x hxZ) (nonCommutingVertex K L y hyZ) := by
      rw [nonCommutingGraph_adj_vertex]
      exact not_not.mpr hxy
    have hvw : ¬ (nonCommutingGraph K L).Adj
        (nonCommutingVertex K L y hyZ) (nonCommutingVertex K L z hzZ) := by
      rw [nonCommutingGraph_adj_vertex]
      exact not_not.mpr hyz
    have huw : ¬ (nonCommutingGraph K L).Adj
        (nonCommutingVertex K L x hxZ) (nonCommutingVertex K L z hzZ) :=
      hCM.trans _ _ _ huv hvw
    rw [nonCommutingGraph_adj_vertex] at huw
    exact not_not.mp huw

end CompleteMultipartiteChar

/-- A $K$-Lie algebra $L$ is directly indecomposable if in every direct product decomposition
$L \cong A \times B$, one of the factors $A$ or $B$ is trivial (`Subsingleton`). -/
def IsDirectlyIndecomposableLieAlgebra.{uK, uL, uA, uB} (K : Type uK) (L : Type uL)
    [Field K] [LieRing L] [LieAlgebra K L] : Prop :=
  ∀ (A : Type uA) (B : Type uB) [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B],
    Nonempty (L ≃ₗ⁅K⁆ A × B) → Subsingleton A ∨ Subsingleton B

@[simp]
theorem isDirectlyIndecomposableLieAlgebra_iff.{uK, uL, uA, uB} (K : Type uK) (L : Type uL)
    [Field K] [LieRing L] [LieAlgebra K L] :
    IsDirectlyIndecomposableLieAlgebra.{uK, uL, uA, uB} K L ↔
      ∀ (A : Type uA) (B : Type uB) [LieRing A] [LieAlgebra K A] [LieRing B] [LieAlgebra K B],
        Nonempty (L ≃ₗ⁅K⁆ A × B) → Subsingleton A ∨ Subsingleton B :=
  Iff.rfl

private lemma center_eq_bot_of_not_isLieAbelian_of_isCT {K₂ 𝔤 : Type*}
    [Field K₂] [LieRing 𝔤] [LieAlgebra K₂ 𝔤]
    (hna : ¬ IsLieAbelian 𝔤) (hCT : IsCTLieAlgebra 𝔤) :
    LieAlgebra.center K₂ 𝔤 = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [LieSubmodule.mem_bot]
  by_contra hz0
  rw [isLieAbelian_iff_forall_lie_eq_zero 𝔤] at hna
  push Not at hna
  obtain ⟨x, y, hxy⟩ := hna
  have hx0 : x ≠ 0 := fun h0 ↦ hxy (by rw [h0, zero_lie])
  have hy0 : y ≠ 0 := fun h0 ↦ hxy (by rw [h0, lie_zero])
  have hxz : ⁅x, z⁆ = 0 := by
    rw [← lie_skew, (mem_center_iff K₂ 𝔤).mp hz x, neg_zero]
  have hzy : ⁅z, y⁆ = 0 := (mem_center_iff K₂ 𝔤).mp hz y
  exact hxy ((isCTLieAlgebra_iff 𝔤).mp hCT x z y hx0 hz0 hy0 hxz hzy)

private lemma isDirectlyIndecomposable_of_center_eq_bot_of_isCT.{uK, uL, uA, uB}
    (K : Type uK) (L : Type uL) [Field K] [LieRing L] [LieAlgebra K L]
    (hZ : LieAlgebra.center K L = ⊥) (hCT : IsCTLieAlgebra L) :
    IsDirectlyIndecomposableLieAlgebra.{uK, uL, uA, uB} K L := by
  intro A B _ _ _ _ ⟨eL⟩
  by_cases hA : Subsingleton A
  · exact Or.inl hA
  right
  by_contra hB
  have hntA : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
  have hntB : Nontrivial B := not_subsingleton_iff_nontrivial.mp hB
  obtain ⟨a, ha0⟩ := @exists_ne A hntA 0
  obtain ⟨b, hb0⟩ := @exists_ne B hntB 0
  have hxa0 : eL.symm (a, 0) ≠ 0 := by
    intro h0
    have := congrArg eL h0
    simp [ha0] at this
  have hxaZ : eL.symm (a, 0) ∉ LieAlgebra.center K L := by
    intro h
    rw [hZ, LieSubmodule.mem_bot] at h
    exact hxa0 h
  rw [mem_center_iff] at hxaZ
  push Not at hxaZ
  obtain ⟨wa, hwa⟩ := hxaZ
  have ha2 : ⁅a, (eL wa).1⁆ ≠ 0 := by
    intro h0
    apply hwa
    apply eL.injective
    simp [h0]
  have ha20 : (eL wa).1 ≠ 0 := fun h0 ↦ ha2 (by rw [h0, lie_zero])
  have hyb0 : eL.symm (0, b) ≠ 0 := by
    intro h0
    have := congrArg eL h0
    simp [hb0] at this
  have hybZ : eL.symm (0, b) ∉ LieAlgebra.center K L := by
    intro h
    rw [hZ, LieSubmodule.mem_bot] at h
    exact hyb0 h
  rw [mem_center_iff] at hybZ
  push Not at hybZ
  obtain ⟨wb, hwb⟩ := hybZ
  have hb2 : ⁅b, (eL wb).2⁆ ≠ 0 := by
    intro h0
    apply hwb
    apply eL.injective
    simp [h0]
  have hb20 : (eL wb).2 ≠ 0 := fun h0 ↦ hb2 (by rw [h0, lie_zero])
  have hza0 : eL.symm ((eL wa).1, 0) ≠ 0 := by
    intro h0
    have := congrArg eL h0
    simp [ha20] at this
  have hxy : ⁅eL.symm (a, 0), eL.symm (0, b)⁆ = 0 := by
    apply eL.injective
    simp
  have hyz : ⁅eL.symm (0, b), eL.symm ((eL wa).1, 0)⁆ = 0 := by
    apply eL.injective
    simp
  have hxz : ⁅eL.symm (a, 0), eL.symm ((eL wa).1, 0)⁆ = 0 :=
    (isCTLieAlgebra_iff L).mp hCT _ _ _ hxa0 hyb0 hza0 hxy hyz
  have hxz' := congrArg eL hxz
  rw [eL.map_lie, LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply, map_zero] at hxz'
  exact ha2 (congrArg Prod.fst hxz')

/-- Corollary 3.5: if $L$ has trivial center and
$\Gamma_L \cong \Gamma_{\mathfrak{g}}$ for a non-abelian CT Lie algebra $\mathfrak{g}$, then $L$
is CT and directly indecomposable. -/
theorem isCTLieAlgebra_and_directlyIndecomposable_of_iso.{uK₁, uL, uK₂, u𝔤, uA, uB}
    (K : Type uK₁) (L : Type uL) [Field K] [LieRing L] [LieAlgebra K L]
    {K₂ : Type uK₂} {𝔤 : Type u𝔤} [Field K₂] [LieRing 𝔤] [LieAlgebra K₂ 𝔤]
    (hZ : LieAlgebra.center K L = ⊥) (hna : ¬ IsLieAbelian 𝔤) (hCT : IsCTLieAlgebra 𝔤)
    (e : nonCommutingGraph K L ≃g nonCommutingGraph K₂ 𝔤) :
    IsCTLieAlgebra L ∧ IsDirectlyIndecomposableLieAlgebra.{uK₁, uL, uA, uB} K L := by
  have hZ𝔤 : LieAlgebra.center K₂ 𝔤 = ⊥ :=
    center_eq_bot_of_not_isLieAbelian_of_isCT hna hCT
  have hCM𝔤 : (nonCommutingGraph K₂ 𝔤).IsCompleteMultipartite :=
    (isCTLieAlgebra_iff_isCompleteMultipartite K₂ 𝔤 hZ𝔤).mp hCT
  have hCML : (nonCommutingGraph K L).IsCompleteMultipartite :=
    hCM𝔤.comap e.toEmbedding
  have hCTL : IsCTLieAlgebra L :=
    (isCTLieAlgebra_iff_isCompleteMultipartite K L hZ).mpr hCML
  exact ⟨hCTL, isDirectlyIndecomposable_of_center_eq_bot_of_isCT K L hZ hCTL⟩

end CTLieAlgebras

section HeisenbergExample

variable (K : Type*) [Field K]

/-- Example 3.11 (1): the $3$-dimensional Heisenberg Lie algebra over any field $K$ is an AC
Lie algebra. -/
theorem isACLieAlgebra_heisenberg : IsACLieAlgebra K (TauCeti.heisenberg K) := by
  rw [isACLieAlgebra_iff]
  intro u v w _ hv _ huv hvw
  have hnot_both : (v : Matrix (Fin 3) (Fin 3) K) 0 1 ≠ 0 ∨
      (v : Matrix (Fin 3) (Fin 3) K) 1 2 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hv
    have hv_eq := TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ v
    rw [hboth.1, hboth.2, zero_smul, zero_smul, zero_add, zero_add] at hv_eq
    change v ∈ (LieAlgebra.center K (TauCeti.heisenberg K)).toSubmodule
    rw [TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ, hv_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  rw [TauCeti.lie_eq_smul_heisenbergZ, TauCeti.smul_heisenbergZ_eq_zero_iff] at huv hvw ⊢
  set u01 := (u : Matrix (Fin 3) (Fin 3) K) 0 1
  set u12 := (u : Matrix (Fin 3) (Fin 3) K) 1 2
  set v01 := (v : Matrix (Fin 3) (Fin 3) K) 0 1
  set v12 := (v : Matrix (Fin 3) (Fin 3) K) 1 2
  set w01 := (w : Matrix (Fin 3) (Fin 3) K) 0 1
  set w12 := (w : Matrix (Fin 3) (Fin 3) K) 1 2
  rcases hnot_both with hv01 | hv12
  · have hmul : v01 * (u01 * w12 - w01 * u12) = 0 := by
      linear_combination u01 * hvw + w01 * huv
    exact (mul_eq_zero.mp hmul).resolve_left hv01
  · have hmul : v12 * (u01 * w12 - w01 * u12) = 0 := by
      linear_combination w12 * huv + u12 * hvw
    exact (mul_eq_zero.mp hmul).resolve_left hv12

/-- Example 3.11 (2): the $3$-dimensional Heisenberg Lie algebra over any field $K$ is not a CT
Lie algebra, since $[x, z] = [z, y] = 0$ while $[x, y] = z \neq 0$. -/
theorem not_isCTLieAlgebra_heisenberg : ¬ IsCTLieAlgebra (TauCeti.heisenberg K) := by
  intro hCT
  have hxy : ⁅TauCeti.heisenbergX K, TauCeti.heisenbergY K⁆ ≠ 0 := by
    rw [TauCeti.lie_heisenbergX_heisenbergY]
    exact TauCeti.heisenbergZ_ne_zero
  have hx0 : TauCeti.heisenbergX K ≠ 0 := fun h0 ↦ hxy (by rw [h0, zero_lie])
  have hy0 : TauCeti.heisenbergY K ≠ 0 := fun h0 ↦ hxy (by rw [h0, lie_zero])
  have hz0 : TauCeti.heisenbergZ K ≠ 0 := TauCeti.heisenbergZ_ne_zero
  exact hxy ((isCTLieAlgebra_iff _).mp hCT _ _ _ hx0 hz0 hy0
    (TauCeti.lie_heisenbergZ _) (TauCeti.heisenbergZ_lie _))

end HeisenbergExample

section ACLieAlgebras

variable (K : Type*) (L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- Lemma 3.12: four equivalent characterizations of AC Lie algebras. -/
theorem tfae_isACLieAlgebra :
    [IsACLieAlgebra K L,
      ∀ x : L, x ∉ LieAlgebra.center K L → IsLieAbelian (centralizerElem K L x),
      ∀ x y : L, x ∉ LieAlgebra.center K L → y ∉ LieAlgebra.center K L →
        ⁅x, y⁆ = 0 → centralizerElem K L x = centralizerElem K L y,
      ∀ I J : LieSubalgebra K L,
        (LieAlgebra.center K L : LieSubalgebra K L) < centralizerSubalgebra K L (I : Set L) →
        centralizerSubalgebra K L (I : Set L) ≤ centralizerSubalgebra K L (J : Set L) →
        centralizerSubalgebra K L (J : Set L) < ⊤ →
        centralizerSubalgebra K L (I : Set L) = centralizerSubalgebra K L (J : Set L)].TFAE := by
  tfae_have 1 → 2 := by
    intro hAC x hx
    rw [isLieAbelian_iff_forall_lie_eq_zero]
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    ext
    change ⁅u, v⁆ = 0
    by_cases huZ : u ∈ LieAlgebra.center K L
    · exact (mem_center_iff K L).mp huZ v
    by_cases hvZ : v ∈ LieAlgebra.center K L
    · rw [← lie_skew, (mem_center_iff K L).mp hvZ u, neg_zero]
    have hux : ⁅u, x⁆ = 0 := (mem_centralizerElem K L).mp hu
    have hxv : ⁅x, v⁆ = 0 := by
      rw [← lie_skew, (mem_centralizerElem K L).mp hv, neg_zero]
    exact (isACLieAlgebra_iff K L).mp hAC u x v huZ hx hvZ hux hxv
  tfae_have 2 → 3 := by
    intro h2 x y hx hy hxy
    have hsub : ∀ a b : L, a ∉ LieAlgebra.center K L → ⁅a, b⁆ = 0 →
        centralizerElem K L a ≤ centralizerElem K L b := by
      intro a b ha hab u hu
      have hb_mem : b ∈ centralizerElem K L a := by
        rw [mem_centralizerElem, ← lie_skew, hab, neg_zero]
      have hab_lie := (isLieAbelian_iff_forall_lie_eq_zero _).mp (h2 a ha) ⟨u, hu⟩ ⟨b, hb_mem⟩
      exact (mem_centralizerElem K L).mpr (congrArg Subtype.val hab_lie)
    have hyx : ⁅y, x⁆ = 0 := by rw [← lie_skew, hxy, neg_zero]
    exact le_antisymm (hsub x y hx hxy) (hsub y x hy hyx)
  tfae_have 3 → 1 := by
    intro h3
    rw [isACLieAlgebra_iff]
    intro x y z hx hy hz hxy hyz
    have heq : centralizerElem K L x = centralizerElem K L z :=
      (h3 x y hx hy hxy).trans (h3 y z hy hz hyz)
    have hx_mem : x ∈ centralizerElem K L z := heq ▸ self_mem_centralizerElem K L x
    exact (mem_centralizerElem K L).mp hx_mem
  tfae_have 1 → 4 := by
    intro hAC I J hZlt hIJ hJtop
    refine le_antisymm hIJ fun y hyJ ↦ ?_
    rw [mem_centralizerSubalgebra]
    intro u huI
    by_cases huZ : u ∈ LieAlgebra.center K L
    · rw [← lie_skew, (mem_center_iff K L).mp huZ y, neg_zero]
    by_cases hyZ : y ∈ LieAlgebra.center K L
    · exact (mem_center_iff K L).mp hyZ u
    obtain ⟨w, _, hwJ⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hJtop)
    rw [mem_centralizerSubalgebra] at hwJ
    push Not at hwJ
    obtain ⟨v, hvJ, hwv⟩ := hwJ
    have hvZ : v ∉ LieAlgebra.center K L := by
      intro hvZ
      apply hwv
      rw [← lie_skew, (mem_center_iff K L).mp hvZ w, neg_zero]
    obtain ⟨x, hxI, hxZ⟩ := IsConcreteLE.exists_of_lt hZlt
    have hux : ⁅u, x⁆ = 0 := by
      rw [← lie_skew, (mem_centralizerSubalgebra K L).mp hxI u huI, neg_zero]
    have hxv : ⁅x, v⁆ = 0 :=
      (mem_centralizerSubalgebra K L).mp (hIJ hxI) v hvJ
    have huv : ⁅u, v⁆ = 0 :=
      (isACLieAlgebra_iff K L).mp hAC u x v huZ hxZ hvZ hux hxv
    have hvy : ⁅v, y⁆ = 0 := by
      rw [← lie_skew, (mem_centralizerSubalgebra K L).mp hyJ v hvJ, neg_zero]
    have huy : ⁅u, y⁆ = 0 :=
      (isACLieAlgebra_iff K L).mp hAC u v y huZ hvZ hyZ huv hvy
    rw [← lie_skew, huy, neg_zero]
  tfae_have 4 → 2 := by
    intro h4 x hx
    rw [isLieAbelian_iff_forall_lie_eq_zero]
    rintro ⟨y, hy⟩ ⟨z, hz⟩
    ext
    change ⁅y, z⁆ = 0
    by_contra hyz
    let I : LieSubalgebra K L := LieSubalgebra.lieSpan K L ({x, y} : Set L)
    let J : LieSubalgebra K L := LieSubalgebra.lieSpan K L ({x} : Set L)
    have hJleI : J ≤ I := LieSubalgebra.lieSpan_mono (Set.singleton_subset_iff.mpr (by simp))
    have hCIleCJ : centralizerSubalgebra K L (I : Set L) ≤
        centralizerSubalgebra K L (J : Set L) := by
      intro a ha
      rw [mem_centralizerSubalgebra]
      intro s hsJ
      exact (mem_centralizerSubalgebra K L).mp ha s (hJleI hsJ)
    have hxCI : x ∈ centralizerSubalgebra K L (I : Set L) := by
      rw [mem_centralizerSubalgebra]
      intro s hsI
      have hsub : I ≤ centralizerElem K L x := by
        rw [LieSubalgebra.lieSpan_le]
        intro t ht
        rcases ht with ht | ht
        · rw [ht]; exact self_mem_centralizerElem K L x
        · rw [ht]; exact hy
      rw [← lie_skew, (mem_centralizerElem K L).mp (hsub hsI), neg_zero]
    have hZltCI : (LieAlgebra.center K L : LieSubalgebra K L) <
        centralizerSubalgebra K L (I : Set L) :=
      lt_of_le_of_ne (center_le_centralizerSubalgebra K L _) fun heq ↦
        hx (by
          change x ∈ (LieAlgebra.center K L : LieSubalgebra K L)
          rw [heq]
          exact hxCI)
    have hCJlt : centralizerSubalgebra K L (J : Set L) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hx
      rw [mem_center_iff]
      intro w
      have hwCJ : w ∈ centralizerSubalgebra K L (J : Set L) := htop ▸ trivial
      rw [← lie_skew, (mem_centralizerSubalgebra K L).mp hwCJ x
        (LieSubalgebra.subset_lieSpan (Set.mem_singleton x)), neg_zero]
    have hCIeqCJ := h4 I J hZltCI hCIleCJ hCJlt
    have hzCJ : z ∈ centralizerSubalgebra K L (J : Set L) := by
      rw [mem_centralizerSubalgebra]
      intro s hsJ
      have hsub : J ≤ centralizerElem K L z := by
        rw [LieSubalgebra.lieSpan_le]
        intro t ht
        change t ∈ centralizerElem K L z
        rw [Set.mem_singleton_iff.mp ht, mem_centralizerElem, ← lie_skew,
          (mem_centralizerElem K L).mp hz, neg_zero]
      rw [← lie_skew, (mem_centralizerElem K L).mp (hsub hsJ), neg_zero]
    have hzCI : z ∈ centralizerSubalgebra K L (I : Set L) := hCIeqCJ ▸ hzCJ
    have hzy : ⁅z, y⁆ = 0 :=
      (mem_centralizerSubalgebra K L).mp hzCI y (LieSubalgebra.subset_lieSpan (by simp))
    apply hyz
    rw [← lie_skew, hzy, neg_zero]
  tfae_finish

section GeneralLinearExamples

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Proposition 3.13 (1): $\mathfrak{gl}_2(\mathbb{C})$ is an AC Lie
algebra. -/
theorem isACLieAlgebra_gl_fin_two : IsACLieAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := by
  let slPart (A : Matrix (Fin 2) (Fin 2) ℂ) : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
    ⟨A - ((2 : ℂ)⁻¹ * Matrix.trace A) • (1 : Matrix (Fin 2) (Fin 2) ℂ), by
      change Matrix.trace (A - ((2 : ℂ)⁻¹ * Matrix.trace A) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0
      simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        Nat.cast_ofNat, smul_eq_mul]
      ring⟩
  have hsl_lie : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, ⁅slPart A, slPart B⁆ = 0 ↔ ⁅A, B⁆ = 0 := by
    intro A B
    rw [Subtype.ext_iff, LieAlgebra.SpecialLinear.sl_bracket, ZeroMemClass.coe_zero]
    change (A - ((2 : ℂ)⁻¹ * Matrix.trace A) • 1) * (B - ((2 : ℂ)⁻¹ * Matrix.trace B) • 1) -
      (B - ((2 : ℂ)⁻¹ * Matrix.trace B) • 1) * (A - ((2 : ℂ)⁻¹ * Matrix.trace A) • 1) = 0 ↔
      A * B - B * A = 0
    have hdiff : (A - ((2 : ℂ)⁻¹ * Matrix.trace A) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (B - ((2 : ℂ)⁻¹ * Matrix.trace B) • 1) -
        (B - ((2 : ℂ)⁻¹ * Matrix.trace B) • 1) *
        (A - ((2 : ℂ)⁻¹ * Matrix.trace A) • 1) = A * B - B * A := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
        smul_smul, mul_comm ((2 : ℂ)⁻¹ * Matrix.trace A)]
      abel
    rw [hdiff]
  have hsl_ne : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      A ∉ LieAlgebra.center ℂ (Matrix (Fin 2) (Fin 2) ℂ) → slPart A ≠ 0 := by
    intro A hA h0
    apply hA
    rw [mem_center_iff]
    intro M
    have hA_eq : A = ((2 : ℂ)⁻¹ * Matrix.trace A) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      sub_eq_zero.mp (congrArg Subtype.val h0)
    change A * M - M * A = 0
    rw [hA_eq, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]
  rw [isACLieAlgebra_iff]
  intro A B C hA hB hC hAB hBC
  have hB0 : slPart B ≠ 0 := hsl_ne B hB
  have hBA0 : ⁅slPart B, slPart A⁆ = 0 := by
    rw [hsl_lie, ← lie_skew, hAB, neg_zero]
  have hBC0 : ⁅slPart B, slPart C⁆ = 0 := (hsl_lie B C).mpr hBC
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    (LieAlgebra.SpecialLinear.mem_span_singleton_of_lie_eq_zero h2 hB0 hBA0)
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp
    (LieAlgebra.SpecialLinear.mem_span_singleton_of_lie_eq_zero h2 hB0 hBC0)
  rw [← hsl_lie, ← hr, ← hs, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- Proposition 3.13 (2): for every $n > 2$, $\mathfrak{gl}_n(\mathbb{C})$ is
not an AC Lie algebra. -/
theorem not_isACLieAlgebra_gl_fin_of_two_lt (n : ℕ) (hn : 2 < n) :
    ¬ IsACLieAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := by
  intro hAC
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  have h12 : i1 ≠ i2 := by simp [i1, i2]
  have h02 : i0 ≠ i2 := by simp [i0, i2]
  let X : Matrix (Fin n) (Fin n) ℂ := Matrix.single i0 i1 1
  let Y : Matrix (Fin n) (Fin n) ℂ := Matrix.single i0 i2 1
  let Z : Matrix (Fin n) (Fin n) ℂ := Matrix.single i1 i2 1
  have hXY : ⁅X, Y⁆ = 0 := by
    change Matrix.single i0 i1 (1 : ℂ) * Matrix.single i0 i2 1 -
      Matrix.single i0 i2 1 * Matrix.single i0 i1 1 = 0
    simp [h01.symm, h02.symm]
  have hYZ : ⁅Y, Z⁆ = 0 := by
    change Matrix.single i0 i2 (1 : ℂ) * Matrix.single i1 i2 1 -
      Matrix.single i1 i2 1 * Matrix.single i0 i2 1 = 0
    simp [h12.symm, h02.symm]
  have hXZ : ⁅X, Z⁆ ≠ 0 := by
    intro h0
    have hmul : Matrix.single i0 i1 (1 : ℂ) * Matrix.single i1 i2 1 -
        Matrix.single i1 i2 1 * Matrix.single i0 i1 1 = 0 := h0
    simp only [Matrix.single_mul_single_same, h02.symm,
      Matrix.single_mul_single_of_ne, ne_eq, not_false_eq_true, sub_zero, mul_one] at hmul
    have h10 : (Matrix.single i0 i2 (1 : ℂ)) i0 i2 = (0 : Matrix (Fin n) (Fin n) ℂ) i0 i2 :=
      congrFun (congrFun hmul i0) i2
    simp at h10
  have hXZ' : ⁅X, Z⁆ = 0 := by
    refine (isACLieAlgebra_iff _ _).mp hAC X Y Z ?_ ?_ ?_ hXY hYZ
    · intro hX
      exact hXZ ((mem_center_iff _ _).mp hX Z)
    · intro hY
      have hcomm := (mem_center_iff _ _).mp hY (Matrix.single i2 i0 1)
      have hmul : Matrix.single i0 i2 (1 : ℂ) * Matrix.single i2 i0 1 -
          Matrix.single i2 i0 1 * Matrix.single i0 i2 1 = 0 := hcomm
      rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one] at hmul
      have h00 := congrFun (congrFun hmul i0) i0
      simp [h02.symm] at h00
    · intro hZ
      apply hXZ
      rw [← lie_skew, (mem_center_iff _ _).mp hZ X, neg_zero]
  exact hXZ hXZ'

/-- Boundary case ($n = 1$) for Proposition 3.13: $\mathfrak{gl}_1(\mathbb{C})$ is commutative,
so it is vacuously an AC Lie algebra. -/
theorem isACLieAlgebra_gl_fin_one : IsACLieAlgebra ℂ (Matrix (Fin 1) (Fin 1) ℂ) := by
  rw [isACLieAlgebra_iff]
  intro A _ _ hA
  exfalso
  apply hA
  rw [mem_center_iff]
  intro B
  ext i j
  fin_cases i
  fin_cases j
  change (A * B - B * A) 0 0 = 0
  simp [Matrix.mul_apply, mul_comm]

/-- Boundary case ($n = 0$) for Proposition 3.13: $\mathfrak{gl}_0(\mathbb{C})$ is trivial, so it
is vacuously an AC Lie algebra. -/
theorem isACLieAlgebra_gl_fin_zero : IsACLieAlgebra ℂ (Matrix (Fin 0) (Fin 0) ℂ) := by
  rw [isACLieAlgebra_iff]
  intro A _ _ hA
  exfalso
  apply hA
  rw [mem_center_iff]
  intro B
  ext i
  exact Fin.elim0 i

end GeneralLinearExamples

/-- Theorem 3.14: a Lie algebra $L$ is AC if and only if $\Gamma_L$ is a
complete multipartite graph whose partite sets are the projective centralizers
$P(C_L(x) / Z(L))$. -/
theorem isACLieAlgebra_iff_isCompleteMultipartite_centralizer :
    IsACLieAlgebra K L ↔
      (nonCommutingGraph K L).IsCompleteMultipartite ∧
      ∀ u : Projectivization K (L ⧸ LieAlgebra.center K L),
        {v | ¬ (nonCommutingGraph K L).Adj u v} =
          {v | ∃ y ∈ centralizerElem K L (liftQuotVertex K L u),
            ∃ (hy : y ∉ LieAlgebra.center K L), nonCommutingVertex K L y hy = v} := by
  have hpart : ∀ u : Projectivization K (L ⧸ LieAlgebra.center K L),
      {v | ¬ (nonCommutingGraph K L).Adj u v} =
        {v | ∃ y ∈ centralizerElem K L (liftQuotVertex K L u),
          ∃ (hy : y ∉ LieAlgebra.center K L), nonCommutingVertex K L y hy = v} := by
    intro u
    ext v
    simp only [Set.mem_ofPred_eq, nonCommutingGraph_adj, not_not]
    constructor
    · intro huv
      refine ⟨liftQuotVertex K L v, ?_, liftQuotVertex_notMem_center K L v,
        nonCommutingVertex_liftQuotVertex K L v⟩
      rw [mem_centralizerElem, ← lie_skew, huv, neg_zero]
    · rintro ⟨y, hyC, hyZ, rfl⟩
      have hadj : ¬ (nonCommutingGraph K L).Adj u (nonCommutingVertex K L y hyZ) := by
        rw [← nonCommutingVertex_liftQuotVertex K L u, nonCommutingGraph_adj_vertex, not_not]
        rw [← lie_skew, (mem_centralizerElem K L).mp hyC, neg_zero]
      exact not_not.mp hadj
  constructor
  · intro hAC
    refine ⟨⟨fun u v w huv hvw hadj ↦ ?_⟩, hpart⟩
    rw [nonCommutingGraph_adj] at huv hvw hadj
    push Not at huv hvw
    exact hadj ((isACLieAlgebra_iff K L).mp hAC _ _ _
      (liftQuotVertex_notMem_center K L u)
      (liftQuotVertex_notMem_center K L v)
      (liftQuotVertex_notMem_center K L w) huv hvw)
  · rintro ⟨hCM, _⟩
    rw [isACLieAlgebra_iff]
    intro x y z hx hy hz hxy hyz
    have huv : ¬ (nonCommutingGraph K L).Adj
        (nonCommutingVertex K L x hx) (nonCommutingVertex K L y hy) := by
      rw [nonCommutingGraph_adj_vertex]
      exact not_not.mpr hxy
    have hvw : ¬ (nonCommutingGraph K L).Adj
        (nonCommutingVertex K L y hy) (nonCommutingVertex K L z hz) := by
      rw [nonCommutingGraph_adj_vertex]
      exact not_not.mpr hyz
    have huw : ¬ (nonCommutingGraph K L).Adj
        (nonCommutingVertex K L x hx) (nonCommutingVertex K L z hz) :=
      hCM.trans _ _ _ huv hvw
    rw [nonCommutingGraph_adj_vertex] at huw
    exact not_not.mp huw

end ACLieAlgebras

section FiniteFieldInvariants

/-- Theorem 3.15: for a finite-dimensional AC Lie algebra $L$ over a finite field $K$, the
chromatic number of $\Gamma_L$ equals its clique number. -/
theorem chromaticNumber_eq_cliqueNumber_of_isAC (K : Type*) (L : Type*)
    [Field K] [Finite K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (hAC : IsACLieAlgebra K L) :
    (nonCommutingGraph K L).chromaticNumber = (nonCommutingGraph K L).cliqueNum := by
  classical
  have : Finite (L ⧸ LieAlgebra.center K L) := Module.finite_of_finite K
  let _ : Fintype (Projectivization K (L ⧸ LieAlgebra.center K L)) := Fintype.ofFinite _
  refine le_antisymm ?_ SimpleGraph.cliqueNum_le_chromaticNumber
  have hCM : (nonCommutingGraph K L).IsCompleteMultipartite :=
    ((isACLieAlgebra_iff_isCompleteMultipartite_centralizer K L).mp hAC).1
  obtain ⟨C, hC_clique, hC_card⟩ :=
    SimpleGraph.exists_isNClique_cliqueNum (G := nonCommutingGraph K L)
  have hex_nonadj : ∀ u : Projectivization K (L ⧸ LieAlgebra.center K L),
      ∃ c ∈ C, ¬ (nonCommutingGraph K L).Adj u c := by
    intro u
    by_cases huC : u ∈ C
    · exact ⟨u, huC, (nonCommutingGraph K L).loopless.irrefl u⟩
    · by_contra hall
      push Not at hall
      have hins_clique : (nonCommutingGraph K L).IsClique (insert u C : Finset _) := by
        rw [Finset.coe_insert]
        exact hC_clique.insert fun c hc _ ↦ hall c hc
      have hle := hins_clique.card_le_cliqueNum
      rw [Finset.card_insert_of_notMem huC, hC_card] at hle
      omega
  let eC : C ≃ Fin (nonCommutingGraph K L).cliqueNum := C.equivFinOfCardEq hC_card
  let col : (nonCommutingGraph K L).Coloring (Fin (nonCommutingGraph K L).cliqueNum) :=
    SimpleGraph.Coloring.mk
      (fun u ↦ eC ⟨Classical.choose (hex_nonadj u), (Classical.choose_spec (hex_nonadj u)).1⟩)
      (fun {u v} hadj heq ↦ by
        have hsub : (⟨Classical.choose (hex_nonadj u),
            (Classical.choose_spec (hex_nonadj u)).1⟩ : C) =
            ⟨Classical.choose (hex_nonadj v),
            (Classical.choose_spec (hex_nonadj v)).1⟩ := eC.injective heq
        have hc_eq : Classical.choose (hex_nonadj u) = Classical.choose (hex_nonadj v) :=
          congrArg Subtype.val hsub
        have huc : ¬ (nonCommutingGraph K L).Adj u (Classical.choose (hex_nonadj u)) :=
          (Classical.choose_spec (hex_nonadj u)).2
        have hvc : ¬ (nonCommutingGraph K L).Adj v (Classical.choose (hex_nonadj u)) :=
          hc_eq ▸ (Classical.choose_spec (hex_nonadj v)).2
        have hcv : ¬ (nonCommutingGraph K L).Adj (Classical.choose (hex_nonadj u)) v := by
          rwa [(nonCommutingGraph K L).adj_comm] at hvc
        exact hCM.trans _ _ _ huc hcv hadj)
  exact col.colorable.chromaticNumber_le.trans_eq (by simp)

/-- Theorem 3.18: for two finite-dimensional Lie algebras $L$ and $\mathfrak{g}$ over the same
finite field $K$ with $\Gamma_L \cong \Gamma_{\mathfrak{g}}$, $|L| = |\mathfrak{g}|$ if and only
if $|Z(L)| = |Z(\mathfrak{g})|$. -/
theorem natCard_eq_iff_natCard_center_eq_of_iso (K : Type*) (L 𝔤 : Type*)
    [Field K] [Finite K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤]
    (e : nonCommutingGraph K L ≃g nonCommutingGraph K 𝔤) :
    Nat.card L = Nat.card 𝔤 ↔
      Nat.card (LieAlgebra.center K L) = Nat.card (LieAlgebra.center K 𝔤) := by
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  set d₁ := Module.finrank K (L ⧸ LieAlgebra.center K L)
  set d₂ := Module.finrank K (𝔤 ⧸ LieAlgebra.center K 𝔤)
  have hsum_eq : ∑ i ∈ Finset.range d₁, Nat.card K ^ i =
      ∑ i ∈ Finset.range d₂, Nat.card K ^ i := by
    rw [← Projectivization.card_of_finrank (k := K) (V := L ⧸ LieAlgebra.center K L) rfl,
      ← Projectivization.card_of_finrank (k := K) (V := 𝔤 ⧸ LieAlgebra.center K 𝔤) rfl]
    exact Nat.card_congr e.toEquiv
  have hsum_strict : ∀ a b : ℕ, a < b →
      (∑ i ∈ Finset.range a, Nat.card K ^ i) < (∑ i ∈ Finset.range b, Nat.card K ^ i) := by
    intro a b hab
    rw [← Finset.sum_range_add_sum_Ico (fun i ↦ Nat.card K ^ i) hab.le, lt_add_iff_pos_right]
    exact Finset.sum_pos (fun i _ ↦ pow_pos Nat.card_pos i)
      ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab⟩⟩
  have hd_eq : d₁ = d₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Nat.lt_irrefl _ (hsum_eq ▸ hsum_strict d₁ d₂ hlt)
    · exact Nat.lt_irrefl _ (hsum_eq.symm ▸ hsum_strict d₂ d₁ hgt)
  have hcardL : Nat.card L = Nat.card K ^ d₁ * Nat.card (LieAlgebra.center K L) := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L),
      Module.natCard_eq_pow_finrank (K := K) (V := LieAlgebra.center K L), ← pow_add]
    congr 1
    have h := Submodule.finrank_quotient_add_finrank (LieAlgebra.center K L).toSubmodule
    exact h.symm
  have hcard𝔤 : Nat.card 𝔤 = Nat.card K ^ d₁ * Nat.card (LieAlgebra.center K 𝔤) := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := 𝔤),
      Module.natCard_eq_pow_finrank (K := K) (V := LieAlgebra.center K 𝔤), ← pow_add]
    congr 1
    rw [hd_eq]
    have h := Submodule.finrank_quotient_add_finrank (LieAlgebra.center K 𝔤).toSubmodule
    exact h.symm
  rw [hcardL, hcard𝔤]
  exact Nat.mul_right_inj (pow_ne_zero d₁ (by omega))

end FiniteFieldInvariants

end Papers.arxiv_2505_00726

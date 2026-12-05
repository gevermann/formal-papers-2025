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

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Core Definitions for Non-Commuting Graphs of Projective Spaces

Core definitions and foundational lemmas for the non-commuting graph $\Gamma_L$ on
$\mathbb{P}(L / Z(L))$ associated with a Lie algebra $L$ over a field $K$.

## Main declarations

- `Papers.arxiv_2505_00726.mem_center_iff`: elementwise bracket characterization of $Z(L)$.
- `Papers.arxiv_2505_00726.centralizerSubalgebra`: centralizer Lie subalgebra $C_L(S)$.
- `Papers.arxiv_2505_00726.centralizerElem`: single-element centralizer $C_L(x)$.
- `Papers.arxiv_2505_00726.nonCommutingVertex`: projective vertex $[x] \in \mathbb{P}(L / Z(L))$
  for $x \notin Z(L)$.
- `Papers.arxiv_2505_00726.nonCommutingGraph`: the non-commuting simple graph $\Gamma_L$.
- `Papers.arxiv_2505_00726.IsCTLieAlgebra`: commutative-transitive (CT) Lie algebras.
- `Papers.arxiv_2505_00726.IsACLieAlgebra`: AC Lie algebras (elements outside $Z(L)$ have
  abelian centralizers).
- `Papers.arxiv_2505_00726.IsTwoStepNilpotent`: $2$-step nilpotent Lie algebras.

## Source correspondence

- `main.tex` (`arXiv:2505.00726`), Section 1, Section 2,
  Subsection `\ref{CT}`, and Subsection 3.2.
-/

public section

namespace Papers.arxiv_2505_00726

open Projectivization

section LieRingDefs

variable (L : Type*) [LieRing L]

@[simp]
theorem isLieAbelian_iff_forall_lie_eq_zero :
    IsLieAbelian L ↔ ∀ x y : L, ⁅x, y⁆ = 0 :=
  ⟨fun h ↦ h.trivial, fun h ↦ ⟨h⟩⟩

/-- A Lie algebra $L$ is commutative transitive (CT) if $[x, y] = [y, z] = 0$ implies $[x, z] = 0$
for all $x, y, z \in L \setminus \{0\}$. -/
def IsCTLieAlgebra : Prop :=
  ∀ x y z : L, x ≠ 0 → y ≠ 0 → z ≠ 0 → ⁅x, y⁆ = 0 → ⁅y, z⁆ = 0 → ⁅x, z⁆ = 0

@[simp]
theorem isCTLieAlgebra_iff :
    IsCTLieAlgebra L ↔
      ∀ x y z : L, x ≠ 0 → y ≠ 0 → z ≠ 0 → ⁅x, y⁆ = 0 → ⁅y, z⁆ = 0 → ⁅x, z⁆ = 0 :=
  Iff.rfl

end LieRingDefs

section CoreDefs

variable (K : Type*) (L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

theorem mem_center_iff {x : L} :
    x ∈ LieAlgebra.center K L ↔ ∀ y : L, ⁅x, y⁆ = 0 := by
  rw [← LieAlgebra.self_module_ker_eq_center (R := K), LieModule.mem_ker]

/-- The centralizer Lie subalgebra $C_L(S) = \{y \in L \mid \forall s \in S, [y, s] = 0\}$. -/
def centralizerSubalgebra (S : Set L) : LieSubalgebra K L where
  carrier := {y : L | ∀ s ∈ S, ⁅y, s⁆ = 0}
  add_mem' {a b} ha hb s hs := by rw [add_lie, ha s hs, hb s hs, add_zero]
  zero_mem' s _ := zero_lie s
  smul_mem' c {a} ha s hs := by rw [smul_lie, ha s hs, smul_zero]
  lie_mem' {a b} ha hb s hs := by
    have h := leibniz_lie a b s
    simp [hb s hs, ha s hs]

@[simp]
theorem mem_centralizerSubalgebra {S : Set L} {y : L} :
    y ∈ centralizerSubalgebra K L S ↔ ∀ s ∈ S, ⁅y, s⁆ = 0 := Iff.rfl

/-- The centralizer Lie subalgebra $C_L(x) = \{y \in L \mid [y, x] = 0\}$ of a single element. -/
def centralizerElem (x : L) : LieSubalgebra K L :=
  centralizerSubalgebra K L {x}

@[simp]
theorem mem_centralizerElem {x y : L} :
    y ∈ centralizerElem K L x ↔ ⁅y, x⁆ = 0 := by
  simp [centralizerElem]

theorem center_le_centralizerSubalgebra (S : Set L) :
    (LieAlgebra.center K L : LieSubalgebra K L) ≤ centralizerSubalgebra K L S := by
  intro z hz s _
  exact (mem_center_iff K L).mp hz s

theorem center_le_centralizerElem (x : L) :
    (LieAlgebra.center K L : LieSubalgebra K L) ≤ centralizerElem K L x :=
  center_le_centralizerSubalgebra K L {x}

theorem self_mem_centralizerElem (x : L) : x ∈ centralizerElem K L x := by
  simp

/-- The canonical projection $L \to L / Z(L)$ as a $K$-linear map. -/
@[expose] def centerQuotMk : L →ₗ[K] (L ⧸ LieAlgebra.center K L) :=
  (LieAlgebra.center K L).mkQ

@[simp]
theorem centerQuotMk_apply (x : L) :
    centerQuotMk K L x = LieSubmodule.Quotient.mk' (LieAlgebra.center K L) x := rfl

theorem centerQuotMk_eq_zero_iff (x : L) :
    centerQuotMk K L x = 0 ↔ x ∈ LieAlgebra.center K L :=
  LieSubmodule.Quotient.mk_eq_zero _

theorem centerQuotMk_ne_zero_iff (x : L) :
    centerQuotMk K L x ≠ 0 ↔ x ∉ LieAlgebra.center K L :=
  not_iff_not.mpr (centerQuotMk_eq_zero_iff K L x)

/-- The vertex $[x] \in \mathbb{P}(L / Z(L))$ corresponding to $x \in L \setminus Z(L)$. -/
@[expose] def nonCommutingVertex (x : L) (hx : x ∉ LieAlgebra.center K L) :
    Projectivization K (L ⧸ LieAlgebra.center K L) :=
  Projectivization.mk K (centerQuotMk K L x) ((centerQuotMk_ne_zero_iff K L x).mpr hx)

theorem nonCommutingVertex_def (x : L) (hx : x ∉ LieAlgebra.center K L) :
    nonCommutingVertex K L x hx =
      Projectivization.mk K (centerQuotMk K L x) ((centerQuotMk_ne_zero_iff K L x).mpr hx) :=
  rfl

/-- Lift a nonzero element of $L / Z(L)$ to a representative in $L$. -/
noncomputable def liftQuotVertex (u : Projectivization K (L ⧸ LieAlgebra.center K L)) : L :=
  u.rep.out

theorem centerQuotMk_liftQuotVertex (u : Projectivization K (L ⧸ LieAlgebra.center K L)) :
    centerQuotMk K L (liftQuotVertex K L u) = u.rep :=
  Quotient.out_eq' u.rep

theorem liftQuotVertex_notMem_center (u : Projectivization K (L ⧸ LieAlgebra.center K L)) :
    liftQuotVertex K L u ∉ LieAlgebra.center K L := by
  rw [← centerQuotMk_ne_zero_iff, centerQuotMk_liftQuotVertex]
  exact u.rep_ne_zero

theorem nonCommutingVertex_liftQuotVertex (u : Projectivization K (L ⧸ LieAlgebra.center K L)) :
    nonCommutingVertex K L (liftQuotVertex K L u) (liftQuotVertex_notMem_center K L u) = u := by
  simp only [nonCommutingVertex, centerQuotMk_liftQuotVertex, Projectivization.mk_rep]

private lemma lie_ne_zero_of_quot_eq_smul {x₁ x₂ y₁ y₂ : L} {a b : Kˣ}
    (hx : centerQuotMk K L x₁ = (a : K) • centerQuotMk K L x₂)
    (hy : centerQuotMk K L y₁ = (b : K) • centerQuotMk K L y₂) :
    ⁅x₁, y₁⁆ ≠ 0 ↔ ⁅x₂, y₂⁆ ≠ 0 := by
  have hx' : x₁ - (a : K) • x₂ ∈ LieAlgebra.center K L := by
    rw [← centerQuotMk_eq_zero_iff, map_sub, map_smul, hx, sub_self]
  have hy' : y₁ - (b : K) • y₂ ∈ LieAlgebra.center K L := by
    rw [← centerQuotMk_eq_zero_iff, map_sub, map_smul, hy, sub_self]
  rw [mem_center_iff] at hx' hy'
  have h1 : ⁅x₁, y₁⁆ = (a : K) • ⁅x₂, y₁⁆ := by
    have := hx' y₁; rw [sub_lie, smul_lie, sub_eq_zero] at this; exact this
  have h2 : ⁅x₂, y₁⁆ = (b : K) • ⁅x₂, y₂⁆ := by
    have := hy' x₂
    rw [sub_lie, smul_lie, ← lie_skew y₁ x₂, ← lie_skew y₂ x₂, smul_neg, neg_sub_neg,
      sub_eq_zero] at this
    exact this.symm
  rw [h1, h2, smul_smul, smul_ne_zero_iff]
  exact and_iff_right (mul_ne_zero a.ne_zero b.ne_zero)

/-- The non-commuting graph $\Gamma_L$ with vertex set $\mathbb{P}(L / Z(L))$ where two vertices
$[x]$ and $[y]$ are adjacent if and only if $[x, y] \neq 0$ in $L$. -/
@[expose] noncomputable def nonCommutingGraph :
    SimpleGraph (Projectivization K (L ⧸ LieAlgebra.center K L)) where
  Adj u v := ⁅liftQuotVertex K L u, liftQuotVertex K L v⁆ ≠ 0
  symm := ⟨fun _ _ h ↦ by rwa [← lie_skew, neg_ne_zero]⟩
  loopless := ⟨fun u h ↦ h (lie_self _)⟩

@[simp]
theorem nonCommutingGraph_adj (u v : Projectivization K (L ⧸ LieAlgebra.center K L)) :
    (nonCommutingGraph K L).Adj u v ↔ ⁅liftQuotVertex K L u, liftQuotVertex K L v⁆ ≠ 0 :=
  Iff.rfl

theorem nonCommutingGraph_adj_vertex {x y : L}
    (hx : x ∉ LieAlgebra.center K L) (hy : y ∉ LieAlgebra.center K L) :
    (nonCommutingGraph K L).Adj (nonCommutingVertex K L x hx) (nonCommutingVertex K L y hy) ↔
      ⁅x, y⁆ ≠ 0 := by
  rw [nonCommutingGraph_adj]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K (centerQuotMk K L x)
    ((centerQuotMk_ne_zero_iff K L x).mpr hx)
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep K (centerQuotMk K L y)
    ((centerQuotMk_ne_zero_iff K L y).mpr hy)
  refine @lie_ne_zero_of_quot_eq_smul K L _ _ _ _ _ _ _ a b ?_ ?_
  · rw [centerQuotMk_liftQuotVertex]
    exact ha.symm
  · rw [centerQuotMk_liftQuotVertex]
    exact hb.symm

theorem nonCommutingVertex_eq_iff {x y : L}
    (hx : x ∉ LieAlgebra.center K L) (hy : y ∉ LieAlgebra.center K L) :
    nonCommutingVertex K L x hx = nonCommutingVertex K L y hy ↔
      ∃ c : Kˣ, x - (c : K) • y ∈ LieAlgebra.center K L := by
  unfold nonCommutingVertex
  rw [Projectivization.mk_eq_mk_iff]
  refine exists_congr fun c ↦ ?_
  rw [← centerQuotMk_eq_zero_iff, map_sub, map_smul, sub_eq_zero, eq_comm]
  rfl

theorem nonCommutingVertex_eq_iff' {x y : L}
    (hx : x ∉ LieAlgebra.center K L) (hy : y ∉ LieAlgebra.center K L) :
    nonCommutingVertex K L x hx = nonCommutingVertex K L y hy ↔
      ∃ c : K, c ≠ 0 ∧ x - c • y ∈ LieAlgebra.center K L := by
  rw [nonCommutingVertex_eq_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, c.ne_zero, hc⟩, fun ⟨c, hc0, hc⟩ ↦ ⟨Units.mk0 c hc0, hc⟩⟩

theorem not_isLieAbelian_iff_exists_adj :
    ¬ IsLieAbelian L ↔
      ∃ u v : Projectivization K (L ⧸ LieAlgebra.center K L), (nonCommutingGraph K L).Adj u v := by
  constructor
  · intro hna
    rw [isLieAbelian_iff_forall_lie_eq_zero L] at hna
    push Not at hna
    obtain ⟨x, y, hxy⟩ := hna
    have hx : x ∉ LieAlgebra.center K L := fun hx ↦ hxy ((mem_center_iff K L).mp hx y)
    have hy : y ∉ LieAlgebra.center K L := fun hy ↦ by
      rw [← lie_skew, neg_ne_zero] at hxy
      exact hxy ((mem_center_iff K L).mp hy x)
    exact ⟨nonCommutingVertex K L x hx, nonCommutingVertex K L y hy,
      (nonCommutingGraph_adj_vertex K L hx hy).mpr hxy⟩
  · rintro ⟨u, v, huv⟩ hab
    exact huv (hab.trivial _ _)

/-- A Lie algebra $L$ is an AC Lie algebra if $[x, y] = [y, z] = 0$ implies $[x, z] = 0$
for all $x, y, z \in L \setminus Z(L)$. -/
def IsACLieAlgebra : Prop :=
  ∀ x y z : L, x ∉ LieAlgebra.center K L → y ∉ LieAlgebra.center K L →
    z ∉ LieAlgebra.center K L → ⁅x, y⁆ = 0 → ⁅y, z⁆ = 0 → ⁅x, z⁆ = 0

@[simp]
theorem isACLieAlgebra_iff :
    IsACLieAlgebra K L ↔
      ∀ x y z : L, x ∉ LieAlgebra.center K L → y ∉ LieAlgebra.center K L →
        z ∉ LieAlgebra.center K L → ⁅x, y⁆ = 0 → ⁅y, z⁆ = 0 → ⁅x, z⁆ = 0 :=
  Iff.rfl

theorem IsCTLieAlgebra.isACLieAlgebra (h : IsCTLieAlgebra L) : IsACLieAlgebra K L := by
  intro x y z hx hy hz hxy hyz
  exact h x y z (fun h0 ↦ hx (h0 ▸ (LieAlgebra.center K L).zero_mem))
    (fun h0 ↦ hy (h0 ▸ (LieAlgebra.center K L).zero_mem))
    (fun h0 ↦ hz (h0 ▸ (LieAlgebra.center K L).zero_mem)) hxy hyz

/-- A Lie algebra $L$ is $2$-step nilpotent if $L$ is non-abelian and $[L, [L, L]] = 0$. -/
def IsTwoStepNilpotent : Prop :=
  ¬ IsLieAbelian L ∧ LieModule.lowerCentralSeries K L L 2 = ⊥

@[simp]
theorem isTwoStepNilpotent_iff :
    IsTwoStepNilpotent K L ↔ ¬ IsLieAbelian L ∧ LieModule.lowerCentralSeries K L L 2 = ⊥ :=
  Iff.rfl

/-- For any non-abelian Lie algebra $L$, $\dim(L / Z(L)) \ge 2$. -/
theorem two_le_finrank_quotient_center [FiniteDimensional K L] (hna : ¬ IsLieAbelian L) :
    2 ≤ Module.finrank K (L ⧸ LieAlgebra.center K L) := by
  by_contra hlt
  push Not at hlt
  apply hna
  rw [isLieAbelian_iff_forall_lie_eq_zero L]
  intro x y
  have hle1 : Module.finrank K (L ⧸ LieAlgebra.center K L) ≤ 1 := by omega
  rw [finrank_le_one_iff] at hle1
  obtain ⟨v, hv⟩ := hle1
  obtain ⟨a, ha⟩ := hv (centerQuotMk K L x)
  obtain ⟨b, hb⟩ := hv (centerQuotMk K L y)
  obtain ⟨w, hw⟩ := LieSubmodule.Quotient.surjective_mk' (LieAlgebra.center K L) v
  have hxw : x - a • w ∈ LieAlgebra.center K L := by
    rw [← centerQuotMk_eq_zero_iff, map_sub, map_smul, ← ha, centerQuotMk_apply, hw, sub_self]
  have hyw : y - b • w ∈ LieAlgebra.center K L := by
    rw [← centerQuotMk_eq_zero_iff, map_sub, map_smul, ← hb, centerQuotMk_apply, hw, sub_self]
  rw [mem_center_iff] at hxw hyw
  have h1 : ⁅x, y⁆ = a • ⁅w, y⁆ := by
    have := hxw y; rw [sub_lie, smul_lie, sub_eq_zero] at this; exact this
  have h2 : ⁅w, y⁆ = b • ⁅w, w⁆ := by
    have := hyw w
    rw [sub_lie, smul_lie, ← lie_skew y w, ← lie_skew w w, smul_neg, neg_sub_neg,
      sub_eq_zero] at this
    exact this.symm
  rw [h1, h2, lie_self, smul_zero, smul_zero]

/-- Every vertex $u$ of $\Gamma_L$ has at least one neighbor. -/
theorem exists_adj_of_vertex (u : Projectivization K (L ⧸ LieAlgebra.center K L)) :
    ∃ u' : Projectivization K (L ⧸ LieAlgebra.center K L), (nonCommutingGraph K L).Adj u u' := by
  by_contra hall
  push Not at hall
  apply liftQuotVertex_notMem_center K L u
  rw [mem_center_iff]
  intro w
  by_cases hwZ : w ∈ LieAlgebra.center K L
  · rw [← lie_skew, (mem_center_iff K L).mp hwZ _, neg_zero]
  · have hadj : ⁅liftQuotVertex K L u,
        liftQuotVertex K L (nonCommutingVertex K L w hwZ)⁆ = 0 := by
      by_contra hne; exact hall (nonCommutingVertex K L w hwZ) hne
    have heq := nonCommutingVertex_liftQuotVertex K L (nonCommutingVertex K L w hwZ)
    rw [nonCommutingVertex_eq_iff] at heq
    obtain ⟨c, hc⟩ := heq
    rw [mem_center_iff] at hc
    have hcomm := hc (liftQuotVertex K L u)
    have hadj' : ⁅liftQuotVertex K L (nonCommutingVertex K L w hwZ), liftQuotVertex K L u⁆ = 0 := by
      rw [← lie_skew, hadj, neg_zero]
    rw [sub_lie, smul_lie, hadj', zero_sub, neg_eq_zero,
      smul_eq_zero, or_iff_right c.ne_zero, ← lie_skew, neg_eq_zero] at hcomm
    exact hcomm

/-- Any two vertices in $\Gamma_L$ have a common neighbor. -/
theorem exists_common_adj (u v : Projectivization K (L ⧸ LieAlgebra.center K L)) :
    ∃ w : Projectivization K (L ⧸ LieAlgebra.center K L),
      (nonCommutingGraph K L).Adj u w ∧ (nonCommutingGraph K L).Adj w v := by
  obtain ⟨u', huu'⟩ := exists_adj_of_vertex K L u
  obtain ⟨v', hvv'⟩ := exists_adj_of_vertex K L v
  by_cases hvu' : (nonCommutingGraph K L).Adj u' v
  · exact ⟨u', huu', hvu'⟩
  by_cases huv' : (nonCommutingGraph K L).Adj u v'
  · exact ⟨v', huv', hvv'.symm⟩
  have h1 : ⁅liftQuotVertex K L u', liftQuotVertex K L v⁆ = 0 := by
    by_contra hne; exact hvu' hne
  have h2 : ⁅liftQuotVertex K L u, liftQuotVertex K L v'⁆ = 0 := by
    by_contra hne; exact huv' hne
  set z := liftQuotVertex K L u' + liftQuotVertex K L v'
  have hzZ : z ∉ LieAlgebra.center K L := by
    intro hzZ
    have hzc := (mem_center_iff K L).mp hzZ (liftQuotVertex K L u)
    have h2' : ⁅liftQuotVertex K L v', liftQuotVertex K L u⁆ = 0 := by
      rw [← lie_skew, h2, neg_zero]
    rw [add_lie, h2', add_zero, ← lie_skew, neg_eq_zero] at hzc
    exact huu' hzc
  refine ⟨nonCommutingVertex K L z hzZ, ?_, ?_⟩
  · rw [← nonCommutingVertex_liftQuotVertex K L u, nonCommutingGraph_adj_vertex, lie_add, h2,
      add_zero]
    exact huu'
  · rw [← nonCommutingVertex_liftQuotVertex K L v, nonCommutingGraph_adj_vertex, add_lie, h1,
      zero_add]
    exact hvv'.symm

end CoreDefs

end Papers.arxiv_2505_00726

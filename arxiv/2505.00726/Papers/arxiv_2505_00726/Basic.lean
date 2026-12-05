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

public import PaperLib.Combinatorics.SimpleGraph.Eulerian
public import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Papers.arxiv_2505_00726.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Basic Graph-Theoretic Properties of Non-Commuting Graphs

Finiteness, vertex degrees, regularity, completeness, connectedness, diameter, girth,
Hamiltonicity, Eulerian circuits, and vertex connectivity of $\Gamma_L$.

## Main declarations

- `Papers.arxiv_2505_00726.finite_nonCommutingGraph_iff` and
  `Papers.arxiv_2505_00726.isRegular_nonCommutingGraph_iff`: Proposition 2.1.
- `Papers.arxiv_2505_00726.nonCommutingGraph_eq_top_iff`: Proposition 2.2.
- `Papers.arxiv_2505_00726.connected_nonCommutingGraph`,
  `Papers.arxiv_2505_00726.diam_nonCommutingGraph`,
  `Papers.arxiv_2505_00726.girth_nonCommutingGraph`: Theorem 2.3.
- `Papers.arxiv_2505_00726.isHamiltonian_nonCommutingGraph`: Theorem 2.4.
- `Papers.arxiv_2505_00726.exists_closed_isEulerian_nonCommutingGraph`:
  Theorem 2.5.
- `Papers.arxiv_2505_00726.one_lt_vertexConnectivity_nonCommutingGraph`: Theorem 2.7.

## Source correspondence

- `main.tex` (`arXiv:2505.00726`), Section 2:
  Proposition `\label{basic}`, Proposition 2.2, Theorem `\label{diameter}`,
  Theorem `\label{Hamilton}`, Theorem `\label{Eulerian}`, and Theorem 2.7.
-/

public section

namespace Papers.arxiv_2505_00726

open Projectivization

section SectionTwoBasic

variable (K : Type*) (L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- Proposition 2.1 (1): for a finite-dimensional non-abelian Lie algebra $L$,
$\Gamma_L$ is finite if and only if $\dim(L / Z(L)) = 1$ or $K$ is finite. -/
theorem finite_nonCommutingGraph_iff [FiniteDimensional K L] (hna : ¬ IsLieAbelian L) :
    Finite (Projectivization K (L ⧸ LieAlgebra.center K L)) ↔
      Module.finrank K (L ⧸ LieAlgebra.center K L) = 1 ∨ Finite K := by
  have htwo := two_le_finrank_quotient_center K L hna
  constructor
  · intro hfin
    right
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let b := Module.finBasisOfFinrankEq K (L ⧸ LieAlgebra.center K L) rfl
    let i0 : Fin (Module.finrank K (L ⧸ LieAlgebra.center K L)) := ⟨0, by omega⟩
    let i1 : Fin (Module.finrank K (L ⧸ LieAlgebra.center K L)) := ⟨1, by omega⟩
    have hij : i0 ≠ i1 := by simp [i0, i1]
    let f : K → Projectivization K (L ⧸ LieAlgebra.center K L) := fun c ↦
      Projectivization.mk K (b i0 + c • b i1) (fun h0 ↦ by
        have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent
          (fun i ↦ if i = i0 then (1 : K) else if i = i1 then c else 0) (by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
            have hrem : ∑ x ∈ Finset.univ.erase i0,
                (if x = i0 then (1 : K) else if x = i1 then c else 0) • b x =
                c • b i1 := by
              rw [Finset.sum_eq_single i1]
              · simp [hij.symm]
              · intro x hx hxi1
                simp [(Finset.mem_erase.mp hx).1, hxi1]
              · intro hnot
                exfalso; apply hnot
                exact Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i1⟩
            rw [hrem]
            simp [h0]) i0
        simp at hlin)
    have hf : Function.Injective f := by
      intro c₁ c₂ heq
      rw [Projectivization.mk_eq_mk_iff] at heq
      obtain ⟨u, hu⟩ := heq
      have hrep0 : (u : K) = 1 := by
        simpa [Units.smul_def, hij] using congrArg (fun v ↦ b.repr v i0) hu
      have hrep1 : (u : K) * c₂ = c₁ := by
        simpa [Units.smul_def, hij.symm] using congrArg (fun v ↦ b.repr v i1) hu
      calc c₁ = (u : K) * c₂ := hrep1.symm
        _ = 1 * c₂ := by rw [hrep0]
        _ = c₂ := one_mul c₂
    exact not_finite_iff_infinite.mpr (Infinite.of_injective f hf) hfin
  · rintro (h1 | hfinK)
    · omega
    · have : Finite (L ⧸ LieAlgebra.center K L) := Module.finite_of_finite K
      infer_instance

/-- Degree formula for a vertex $[x]$ of $\Gamma_L$ over a finite field:
$\deg([x]) = \sum_{i = r - s}^{n - s - 1} q^i$, where $n = \dim L$, $r = \dim C_L(x)$,
and $s = \dim Z(L)$. -/
theorem degree_nonCommutingVertex [Finite K] [FiniteDimensional K L]
    [Fintype (Projectivization K (L ⧸ LieAlgebra.center K L))]
    [DecidableRel (nonCommutingGraph K L).Adj]
    {x : L} (hx : x ∉ LieAlgebra.center K L) :
    (nonCommutingGraph K L).degree (nonCommutingVertex K L x hx) =
      ∑ i ∈ Finset.Ico
        (Module.finrank K (centralizerElem K L x) - Module.finrank K (LieAlgebra.center K L))
        (Module.finrank K L - Module.finrank K (LieAlgebra.center K L)),
        Nat.card K ^ i := by
  classical
  let Z : Submodule K L := (LieAlgebra.center K L).toSubmodule
  let C : Submodule K L := (centralizerElem K L x).toSubmodule
  let Q := L ⧸ LieAlgebra.center K L
  let CQ : Submodule K Q := C.map (centerQuotMk K L)
  have hZC : Z ≤ C := center_le_centralizerElem K L x
  have hfin_CQ : Module.finrank K CQ =
      Module.finrank K (centralizerElem K L x) - Module.finrank K (LieAlgebra.center K L) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ((centerQuotMk K L).domRestrict C)
    have hrange : LinearMap.range ((centerQuotMk K L).domRestrict C) = CQ := by
      ext v; simp [CQ]
    have hkeq : LinearMap.ker ((centerQuotMk K L).domRestrict C) = Z.comap C.subtype := by
      ext ⟨y, hy⟩
      simp [Z]
    have hker' : Module.finrank K (Z.comap C.subtype) = Module.finrank K Z := by
      have hmap : (Z.comap C.subtype).map C.subtype = Z := by
        rw [Submodule.map_comap_eq, inf_of_le_right]
        simpa using hZC
      have hfr := Submodule.finrank_map_subtype_eq C (Z.comap C.subtype)
      rw [hmap] at hfr
      exact hfr.symm
    have h1' : Module.finrank K CQ + Module.finrank K Z = Module.finrank K C := by
      rw [← hrange, ← hker', ← hkeq]
      exact h1
    have hZleC : Module.finrank K Z ≤ Module.finrank K C := Submodule.finrank_mono hZC
    change Module.finrank K CQ = Module.finrank K C - Module.finrank K Z
    omega
  have hfin_Q : Module.finrank K Q =
      Module.finrank K L - Module.finrank K (LieAlgebra.center K L) := by
    have h := Submodule.finrank_quotient_add_finrank Z
    have hZeq : Module.finrank K Z = Module.finrank K (LieAlgebra.center K L) := rfl
    have hQeq : Module.finrank K (L ⧸ Z) = Module.finrank K Q := rfl
    omega
  have hle : Module.finrank K CQ ≤ Module.finrank K Q := Submodule.finrank_le CQ
  have : Finite Q := Module.finite_of_finite K
  have : Fintype (Projectivization K CQ) := Fintype.ofFinite _
  have hcard_Q : Fintype.card (Projectivization K Q) =
      ∑ i ∈ Finset.range (Module.finrank K Q), Nat.card K ^ i := by
    rw [← Nat.card_eq_fintype_card]
    exact Projectivization.card_of_finrank (k := K) (V := Q) rfl
  have hcard_CQ : Fintype.card (Projectivization K CQ) =
      ∑ i ∈ Finset.range (Module.finrank K CQ), Nat.card K ^ i := by
    rw [← Nat.card_eq_fintype_card]
    exact Projectivization.card_of_finrank (k := K) (V := CQ) rfl
  let emb : Projectivization K CQ ↪ Projectivization K Q :=
    ⟨Projectivization.map CQ.subtype (Submodule.injective_subtype CQ),
      Projectivization.map_injective CQ.subtype (Submodule.injective_subtype CQ)⟩
  have hcompl : (nonCommutingGraph K L).neighborFinset (nonCommutingVertex K L x hx) =
      Finset.univ \ Finset.univ.map emb := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map, emb,
      Function.Embedding.coeFn_mk]
    rw [SimpleGraph.mem_neighborFinset]
    conv_lhs => rw [← nonCommutingVertex_liftQuotVertex K L u]
    rw [nonCommutingGraph_adj_vertex, ← lie_skew, neg_ne_zero, not_iff_not]
    constructor
    · intro hmem
      have hyC : liftQuotVertex K L u ∈ C := (mem_centralizerElem K L).mpr hmem
      have hyCQ : centerQuotMk K L (liftQuotVertex K L u) ∈ CQ := Submodule.mem_map_of_mem hyC
      refine ⟨Projectivization.mk K ⟨_, hyCQ⟩ (by
        intro h0
        apply liftQuotVertex_notMem_center K L u
        rw [← centerQuotMk_eq_zero_iff]
        exact congrArg Subtype.val h0), ?_⟩
      rw [Projectivization.map_mk]
      exact nonCommutingVertex_liftQuotVertex K L u
    · rintro ⟨w, rfl⟩
      rw [← Projectivization.mk_rep w, Projectivization.map_mk]
      obtain ⟨y, hyC, hy_eq⟩ := Submodule.mem_map.mp w.rep.2
      have hyZ : y ∉ LieAlgebra.center K L := by
        intro hyZ
        apply w.rep_ne_zero
        ext
        change (w.rep : Q) = 0
        rw [← hy_eq, centerQuotMk_eq_zero_iff]
        exact hyZ
      have heq := nonCommutingVertex_liftQuotVertex K L (nonCommutingVertex K L y hyZ)
      have hmk_eq : Projectivization.mk K (CQ.subtype w.rep)
          (Function.Injective.ne (Submodule.injective_subtype CQ) w.rep_ne_zero) =
          nonCommutingVertex K L y hyZ := by
        rw [nonCommutingVertex_def]
        congr 1
        exact hy_eq.symm
      rw [hmk_eq]
      rw [nonCommutingVertex_eq_iff] at heq
      obtain ⟨c, hc⟩ := heq
      rw [mem_center_iff] at hc
      have hcomm :
          ⁅liftQuotVertex K L (nonCommutingVertex K L y hyZ), x⁆ - (c : K) • ⁅y, x⁆ = 0 := by
        have := hc x; rwa [sub_lie, smul_lie] at this
      have hyx : ⁅y, x⁆ = 0 := (mem_centralizerElem K L).mp hyC
      rw [sub_eq_zero, hyx, smul_zero] at hcomm
      exact hcomm
  have hsub_ico : ∑ i ∈ Finset.Ico (Module.finrank K CQ) (Module.finrank K Q), Nat.card K ^ i =
      ∑ i ∈ Finset.range (Module.finrank K Q), Nat.card K ^ i -
      ∑ i ∈ Finset.range (Module.finrank K CQ), Nat.card K ^ i := by
    have hsum := Finset.sum_range_add_sum_Ico (fun i ↦ Nat.card K ^ i) hle
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hcompl,
    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_map, Finset.card_univ,
    hcard_Q, hcard_CQ, ← hsub_ico, hfin_Q, hfin_CQ]

/-- Proposition 2.1 (2): over a finite field $K$, $\Gamma_L$ is regular if and
only if $\dim(C_L(x)) = \dim(C_L(y))$ for all $x, y \in L \setminus Z(L)$. -/
theorem isRegular_nonCommutingGraph_iff [Finite K] [FiniteDimensional K L]
    [Fintype (Projectivization K (L ⧸ LieAlgebra.center K L))]
    [DecidableRel (nonCommutingGraph K L).Adj] :
    (∃ d : ℕ, (nonCommutingGraph K L).IsRegularOfDegree d) ↔
      ∀ x y : L, x ∉ LieAlgebra.center K L → y ∉ LieAlgebra.center K L →
        Module.finrank K (centralizerElem K L x) = Module.finrank K (centralizerElem K L y) := by
  have hsum_strict : ∀ a b : ℕ, a < b →
      b ≤ Module.finrank K L - Module.finrank K (LieAlgebra.center K L) →
      (∑ i ∈ Finset.Ico b (Module.finrank K L - Module.finrank K (LieAlgebra.center K L)),
        Nat.card K ^ i) <
      (∑ i ∈ Finset.Ico a (Module.finrank K L - Module.finrank K (LieAlgebra.center K L)),
        Nat.card K ^ i) := by
    intro a b hab hb
    rw [← Finset.sum_Ico_consecutive _ hab.le hb, lt_add_iff_pos_left]
    exact Finset.sum_pos (fun i _ ↦ pow_pos Nat.card_pos i)
      ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab⟩⟩
  constructor
  · rintro ⟨d, hd⟩ x y hx hy
    have hdegx := hd (nonCommutingVertex K L x hx)
    have hdegy := hd (nonCommutingVertex K L y hy)
    rw [degree_nonCommutingVertex (K := K) (L := L) hx] at hdegx
    rw [degree_nonCommutingVertex (K := K) (L := L) hy] at hdegy
    have hZle_x : Module.finrank K (LieAlgebra.center K L) ≤
        Module.finrank K (centralizerElem K L x) :=
      Submodule.finrank_mono (center_le_centralizerElem K L x)
    have hZle_y : Module.finrank K (LieAlgebra.center K L) ≤
        Module.finrank K (centralizerElem K L y) :=
      Submodule.finrank_mono (center_le_centralizerElem K L y)
    have hCle_x : Module.finrank K (centralizerElem K L x) ≤ Module.finrank K L :=
      Submodule.finrank_le _
    have hCle_y : Module.finrank K (centralizerElem K L y) ≤ Module.finrank K L :=
      Submodule.finrank_le _
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' := hsum_strict
        (Module.finrank K (centralizerElem K L x) - Module.finrank K (LieAlgebra.center K L))
        (Module.finrank K (centralizerElem K L y) - Module.finrank K (LieAlgebra.center K L))
        (by omega) (by omega)
      rw [hdegx, hdegy] at hlt'
      exact Nat.lt_irrefl _ hlt'
    · have hgt' := hsum_strict
        (Module.finrank K (centralizerElem K L y) - Module.finrank K (LieAlgebra.center K L))
        (Module.finrank K (centralizerElem K L x) - Module.finrank K (LieAlgebra.center K L))
        (by omega) (by omega)
      rw [hdegx, hdegy] at hgt'
      exact Nat.lt_irrefl _ hgt'
  · intro hdim
    by_cases hne : Nonempty (Projectivization K (L ⧸ LieAlgebra.center K L))
    · obtain ⟨u₀⟩ := hne
      refine ⟨(nonCommutingGraph K L).degree u₀, fun u ↦ ?_⟩
      rw [← nonCommutingVertex_liftQuotVertex K L u, ← nonCommutingVertex_liftQuotVertex K L u₀,
        degree_nonCommutingVertex (K := K) (L := L) (liftQuotVertex_notMem_center K L u),
        degree_nonCommutingVertex (K := K) (L := L) (liftQuotVertex_notMem_center K L u₀),
        hdim _ _ (liftQuotVertex_notMem_center K L u) (liftQuotVertex_notMem_center K L u₀)]
    · rw [not_nonempty_iff] at hne
      exact ⟨0, fun u ↦ (hne.false u).elim⟩

/-- Proposition 2.2: $\Gamma_L$ is a complete graph if and only if
$C_L(x) = \mathrm{span}_K \{x\} \sqcup Z(L)$ for all $x \in L \setminus Z(L)$. -/
theorem nonCommutingGraph_eq_top_iff :
    nonCommutingGraph K L = ⊤ ↔
      ∀ x : L, x ∉ LieAlgebra.center K L →
        (centralizerElem K L x).toSubmodule =
          Submodule.span K ({x} : Set L) ⊔ (LieAlgebra.center K L).toSubmodule := by
  constructor
  · intro htop x hx
    apply le_antisymm
    · intro y hy
      by_cases hyZ : y ∈ LieAlgebra.center K L
      · exact Submodule.mem_sup_right hyZ
      · have heq : nonCommutingVertex K L y hyZ = nonCommutingVertex K L x hx := by
          by_contra hne
          have hadj : (nonCommutingGraph K L).Adj
              (nonCommutingVertex K L y hyZ) (nonCommutingVertex K L x hx) := by
            rw [htop]; exact hne
          rw [nonCommutingGraph_adj_vertex] at hadj
          exact hadj ((mem_centralizerElem K L).mp hy)
        rw [nonCommutingVertex_eq_iff] at heq
        obtain ⟨c, hc⟩ := heq
        have : y = (c : K) • x + (y - (c : K) • x) := by abel
        rw [this]
        exact Submodule.add_mem_sup
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))) hc
    · refine sup_le ?_ (center_le_centralizerElem K L x)
      rw [Submodule.span_singleton_le_iff_mem]
      exact self_mem_centralizerElem K L x
  · intro hC
    ext u v
    simp only [SimpleGraph.top_adj]
    rw [← nonCommutingVertex_liftQuotVertex K L u, ← nonCommutingVertex_liftQuotVertex K L v,
      nonCommutingGraph_adj_vertex]
    set x := liftQuotVertex K L u
    set y := liftQuotVertex K L v
    have hx := liftQuotVertex_notMem_center K L u
    have hy := liftQuotVertex_notMem_center K L v
    constructor
    · intro hxy heq
      apply hxy
      rw [nonCommutingVertex_eq_iff] at heq
      obtain ⟨c, hc⟩ := heq
      have := (mem_center_iff K L).mp hc y
      rw [sub_lie, smul_lie, lie_self, smul_zero, sub_zero] at this
      exact this
    · intro hne hyx
      have hyx' : ⁅y, x⁆ = 0 := by rwa [← lie_skew, neg_eq_zero] at hyx
      have hyC : y ∈ (centralizerElem K L x).toSubmodule := (mem_centralizerElem K L).mpr hyx'
      rw [hC x hx, Submodule.mem_sup] at hyC
      obtain ⟨w, hw, z, hz, hywz⟩ := hyC
      rw [Submodule.mem_span_singleton] at hw
      obtain ⟨c, rfl⟩ := hw
      have hc0 : c ≠ 0 := by
        rintro rfl
        have hy_eq : z = y := by simpa using hywz
        have hy' : y ∉ LieAlgebra.center K L := hy
        exact hy' (hy_eq ▸ hz)
      have hyz : y - c • x ∈ LieAlgebra.center K L := by
        have : y - c • x = z := by rw [← hywz]; abel
        rwa [this]
      apply hne
      rw [nonCommutingVertex_eq_iff']
      refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
      have h1 : x - c⁻¹ • y = -(c⁻¹ • (y - c • x)) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hc0, one_smul, neg_sub]
      rw [h1]
      exact (LieAlgebra.center K L).neg_mem ((LieAlgebra.center K L).smul_mem c⁻¹ hyz)

/-- Theorem 2.3: if $V(\Gamma_L)$ has at least two elements, then
$\Gamma_L$ is connected. -/
theorem connected_nonCommutingGraph
    [Nontrivial (Projectivization K (L ⧸ LieAlgebra.center K L))] :
    (nonCommutingGraph K L).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  by_cases hadj : (nonCommutingGraph K L).Adj u v
  · exact hadj.reachable
  obtain ⟨w, huw, hwv⟩ := exists_common_adj K L u v
  exact huw.reachable.trans hwv.reachable

/-- Theorem 2.3: the diameter of $\Gamma_L$ is $1$ or $2$ whenever
$V(\Gamma_L)$ has at least two elements. -/
theorem diam_nonCommutingGraph
    [Nontrivial (Projectivization K (L ⧸ LieAlgebra.center K L))] :
    (nonCommutingGraph K L).diam = 1 ∨ (nonCommutingGraph K L).diam = 2 := by
  have hediam2 : (nonCommutingGraph K L).ediam ≤ 2 := by
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    by_cases hadj : (nonCommutingGraph K L).Adj u v
    · exact ((SimpleGraph.Walk.cons hadj .nil).edist_le).trans (by norm_num)
    obtain ⟨w, huw, hwv⟩ := exists_common_adj K L u v
    have h1 := (SimpleGraph.Walk.cons huw .nil).edist_le
    have h2 := (SimpleGraph.Walk.cons hwv .nil).edist_le
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h1 h2
    calc (nonCommutingGraph K L).edist u v
        ≤ (nonCommutingGraph K L).edist u w + (nonCommutingGraph K L).edist w v :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := by norm_num
  have hediam_ne : (nonCommutingGraph K L).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (by decide) hediam2
  have hdiam_ne : (nonCommutingGraph K L).diam ≠ 0 :=
    SimpleGraph.diam_ne_zero_of_ediam_ne_top hediam_ne
  have hdiam2 : (nonCommutingGraph K L).diam ≤ 2 := by
    have hcast : ((nonCommutingGraph K L).diam : ℕ∞) ≤ 2 := by
      rwa [SimpleGraph.natCast_diam_eq_ediam_iff.mpr hediam_ne]
    exact ENat.natCast_le_natCast.mp hcast
  omega

/-- Theorem 2.3: the girth of $\Gamma_L$ equals $3$ whenever
$V(\Gamma_L)$ has at least two elements. -/
theorem girth_nonCommutingGraph
    [Nontrivial (Projectivization K (L ⧸ LieAlgebra.center K L))] :
    (nonCommutingGraph K L).girth = 3 := by
  have hna : ¬ IsLieAbelian L := by
    intro hab
    obtain ⟨u, _⟩ := exists_pair_ne (Projectivization K (L ⧸ LieAlgebra.center K L))
    exact liftQuotVertex_notMem_center K L u
      ((mem_center_iff K L).mpr fun w ↦ hab.trivial _ _)
  obtain ⟨u, v, huv⟩ := (not_isLieAbelian_iff_exists_adj K L).mp hna
  have hxy : ⁅liftQuotVertex K L u, liftQuotVertex K L v⁆ ≠ 0 := huv
  have hxyZ : liftQuotVertex K L u + liftQuotVertex K L v ∉ LieAlgebra.center K L := by
    intro hZ
    have := (mem_center_iff K L).mp hZ (liftQuotVertex K L u)
    rw [add_lie, lie_self, zero_add, ← lie_skew, neg_eq_zero] at this
    exact hxy this
  let w := nonCommutingVertex K L (liftQuotVertex K L u + liftQuotVertex K L v) hxyZ
  have huw : (nonCommutingGraph K L).Adj u w := by
    rw [← nonCommutingVertex_liftQuotVertex K L u, nonCommutingGraph_adj_vertex, lie_add,
      lie_self, zero_add]
    exact hxy
  have hwv : (nonCommutingGraph K L).Adj w v := by
    rw [← nonCommutingVertex_liftQuotVertex K L v, nonCommutingGraph_adj_vertex, add_lie,
      lie_self, add_zero]
    exact hxy
  let c : (nonCommutingGraph K L).Walk u u :=
    SimpleGraph.Walk.cons huw (SimpleGraph.Walk.cons hwv (SimpleGraph.Walk.cons huv.symm .nil))
  have hc : c.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons .nil (fun h ↦ by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at h
        exact huv.symm.ne h)) (fun h ↦ by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h1 | h2
        · exact hwv.ne h1
        · exact huw.ne h2.symm), fun hmem ↦ ?_⟩
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h2
    · rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨h1a, _⟩ | ⟨h1a, _⟩
      · exact huw.ne h1a
      · exact huv.ne h1a
    · rw [Sym2.eq_iff] at h2
      rcases h2 with ⟨_, h2b⟩ | ⟨_, h2b⟩
      · exact huw.ne h2b.symm
      · exact hwv.ne h2b
  have hnotacyc : ¬ (nonCommutingGraph K L).IsAcyclic := fun hac ↦ hac c hc
  apply le_antisymm
  · exact hc.girth_le_length.trans_eq (by simp [c])
  · exact SimpleGraph.three_le_girth hnotacyc

/-- Theorem 2.4: for a finite-dimensional non-abelian Lie algebra $L$ over a
finite field $K$, $\Gamma_L$ is Hamiltonian. -/
theorem isHamiltonian_nonCommutingGraph [Finite K] [FiniteDimensional K L]
    [Fintype (Projectivization K (L ⧸ LieAlgebra.center K L))]
    [DecidableEq (Projectivization K (L ⧸ LieAlgebra.center K L))]
    (hna : ¬ IsLieAbelian L) :
    (nonCommutingGraph K L).IsHamiltonian := by
  classical
  have : Finite (L ⧸ LieAlgebra.center K L) := Module.finite_of_finite K
  have htwo := two_le_finrank_quotient_center K L hna
  set d := Module.finrank K (L ⧸ LieAlgebra.center K L)
  set q := Nat.card K
  have hq : 2 ≤ q := Finite.one_lt_card
  have hcardV : Fintype.card (Projectivization K (L ⧸ LieAlgebra.center K L)) =
      ∑ i ∈ Finset.range d, q ^ i := by
    rw [← Nat.card_eq_fintype_card]
    exact Projectivization.card_of_finrank (k := K) (V := L ⧸ LieAlgebra.center K L) rfl
  have hcard3 : 3 ≤ Fintype.card (Projectivization K (L ⧸ LieAlgebra.center K L)) := by
    rw [hcardV]
    calc 3 ≤ 1 + q := by omega
      _ = ∑ i ∈ Finset.range 2, q ^ i := by simp [Finset.sum_range_succ]
      _ ≤ ∑ i ∈ Finset.range d, q ^ i := Finset.sum_le_sum_of_subset (Finset.range_mono htwo)
  refine SimpleGraph.isHamiltonian_of_dirac hcard3 fun u ↦ ?_
  rw [← nonCommutingVertex_liftQuotVertex K L u,
    degree_nonCommutingVertex (K := K) (L := L) (liftQuotVertex_notMem_center K L u)]
  set x := liftQuotVertex K L u
  have hx := liftQuotVertex_notMem_center K L u
  have hd_eq : Module.finrank K L - Module.finrank K (LieAlgebra.center K L) = d := by
    have h := Submodule.finrank_quotient_add_finrank (LieAlgebra.center K L).toSubmodule
    change d + Module.finrank K (LieAlgebra.center K L) = Module.finrank K L at h
    omega
  set m := Module.finrank K (centralizerElem K L x) - Module.finrank K (LieAlgebra.center K L)
  have hm_lt : m < d := by
    have hlt_sub : (centralizerElem K L x).toSubmodule < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hx
      rw [mem_center_iff]
      intro y
      have hy : y ∈ (centralizerElem K L x).toSubmodule := htop ▸ Submodule.mem_top
      rw [← lie_skew, neg_eq_zero]
      exact (mem_centralizerElem K L).mp hy
    have hfin_lt : Module.finrank K (centralizerElem K L x) < Module.finrank K L := by
      have := Submodule.finrank_strictMono hlt_sub
      dsimp only at this
      rwa [finrank_top] at this
    have hZle : Module.finrank K (LieAlgebra.center K L) ≤
        Module.finrank K (centralizerElem K L x) :=
      Submodule.finrank_mono (center_le_centralizerElem K L x)
    omega
  have hq_def : q = Nat.card K := rfl
  rw [hd_eq, hcardV, ← hq_def]
  have hsplit : ∑ i ∈ Finset.range d, q ^ i =
      (∑ i ∈ Finset.range m, q ^ i) + (∑ i ∈ Finset.Ico m d, q ^ i) :=
    (Finset.sum_range_add_sum_Ico (fun i ↦ q ^ i) hm_lt.le).symm
  rw [hsplit]
  have hgeom_lt : ∀ k : ℕ, ∑ i ∈ Finset.range k, q ^ i < q ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have : 2 * q ^ k ≤ q ^ k * q := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ hq
      omega
  have htop_term : q ^ m ≤ ∑ i ∈ Finset.Ico m d, q ^ i :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le _) (Finset.mem_Ico.mpr ⟨le_rfl, hm_lt⟩)
  have hgeom := hgeom_lt m
  omega

/-- Theorem 2.5: for a finite-dimensional non-abelian Lie algebra $L$ over
$\mathbb{F}_q$, if $q = 2$, or $q > 2$ and $C_L(x)$ has even codimension for every
$x \in L \setminus Z(L)$, then $\Gamma_L$ admits a closed Eulerian trail. -/
theorem exists_closed_isEulerian_nonCommutingGraph [Finite K] [FiniteDimensional K L]
    [DecidableEq (Projectivization K (L ⧸ LieAlgebra.center K L))]
    (hna : ¬ IsLieAbelian L)
    (heven : Nat.card K = 2 ∨
      (2 < Nat.card K ∧ ∀ x : L, x ∉ LieAlgebra.center K L →
        Even (Module.finrank K L - Module.finrank K (centralizerElem K L x)))) :
    ∃ (u : Projectivization K (L ⧸ LieAlgebra.center K L)) (p : (nonCommutingGraph K L).Walk u u),
      p.IsEulerian := by
  classical
  have : Finite (L ⧸ LieAlgebra.center K L) := Module.finite_of_finite K
  have : Fintype (Projectivization K (L ⧸ LieAlgebra.center K L)) := Fintype.ofFinite _
  have htwo := two_le_finrank_quotient_center K L hna
  have : Nontrivial (Projectivization K (L ⧸ LieAlgebra.center K L)) := by
    rw [← Finite.one_lt_card_iff_nontrivial,
      Projectivization.card_of_finrank (k := K) (V := L ⧸ LieAlgebra.center K L) rfl]
    have hq : 2 ≤ Nat.card K := Finite.one_lt_card
    calc 1 < 1 + Nat.card K := by omega
      _ = ∑ i ∈ Finset.range 2, Nat.card K ^ i := by simp [Finset.sum_range_succ]
      _ ≤ ∑ i ∈ Finset.range (Module.finrank K (L ⧸ LieAlgebra.center K L)), Nat.card K ^ i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono htwo)
  rw [SimpleGraph.exists_vertex_closed_isEulerian_iff]
  refine ⟨inferInstance, (connected_nonCommutingGraph K L).isActiveConnected, fun u ↦ ?_⟩
  rw [← nonCommutingVertex_liftQuotVertex K L u,
    degree_nonCommutingVertex (K := K) (L := L) (liftQuotVertex_notMem_center K L u)]
  set x := liftQuotVertex K L u
  have hx := liftQuotVertex_notMem_center K L u
  set r := Module.finrank K (centralizerElem K L x)
  set s := Module.finrank K (LieAlgebra.center K L)
  set n := Module.finrank K L
  have hsr : 1 ≤ r - s := by
    have hlt_sub : (LieAlgebra.center K L).toSubmodule < (centralizerElem K L x).toSubmodule := by
      refine lt_of_le_of_ne (center_le_centralizerElem K L x) fun h_eq ↦ hx ?_
      have hxC : x ∈ (centralizerElem K L x).toSubmodule := self_mem_centralizerElem K L x
      rw [← h_eq] at hxC
      exact hxC
    have := Submodule.finrank_strictMono hlt_sub
    change s < r at this
    omega
  have hrn : r - s ≤ n - s := by
    have : r ≤ n := Submodule.finrank_le _
    omega
  rcases heven with hq2 | ⟨_, hcodim⟩
  · refine Finset.even_sum _ fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    rw [hq2]
    exact even_two.pow_of_ne_zero (by omega)
  · by_cases hq_even : Even (Nat.card K)
    · refine Finset.even_sum _ fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      exact hq_even.pow_of_ne_zero (by omega)
    · rw [Nat.not_even_iff_odd] at hq_even
      have hcod := hcodim x hx
      have hcard_ico : (Finset.Ico (r - s) (n - s)).card = n - r := by
        rw [Nat.card_Ico]; omega
      have hmod : ∀ i ∈ Finset.Ico (r - s) (n - s), Nat.card K ^ i % 2 = 1 := by
        intro i _
        exact Nat.odd_iff.mp hq_even.pow
      rw [Nat.even_iff, Finset.sum_nat_mod, Finset.sum_congr rfl hmod, Finset.sum_const,
        hcard_ico, smul_eq_mul, mul_one, ← Nat.even_iff]
      exact hcod

/-- Theorem 2.7: if $L$ is a finite-dimensional non-abelian Lie algebra over a finite field,
then the vertex connectivity of $\Gamma_L$ is strictly greater than $1$. -/
theorem one_lt_vertexConnectivity_nonCommutingGraph [Finite K] [FiniteDimensional K L]
    (hna : ¬ IsLieAbelian L) :
    1 < (nonCommutingGraph K L).vertexConnectivity := by
  have : Finite (L ⧸ LieAlgebra.center K L) := Module.finite_of_finite K
  have htwo := two_le_finrank_quotient_center K L hna
  have hcard3 : 3 ≤ ENat.card (Projectivization K (L ⧸ LieAlgebra.center K L)) := by
    rw [ENat.card_eq_coe_natCard,
      Projectivization.card_of_finrank (k := K) (V := L ⧸ LieAlgebra.center K L) rfl]
    have hq : 2 ≤ Nat.card K := Finite.one_lt_card
    have hle : 3 ≤ ∑ i ∈ Finset.range (Module.finrank K (L ⧸ LieAlgebra.center K L)),
        Nat.card K ^ i := by
      calc 3 ≤ 1 + Nat.card K := by omega
        _ = ∑ i ∈ Finset.range 2, Nat.card K ^ i := by simp [Finset.sum_range_succ]
        _ ≤ ∑ i ∈ Finset.range (Module.finrank K (L ⧸ LieAlgebra.center K L)), Nat.card K ^ i :=
          Finset.sum_le_sum_of_subset (Finset.range_mono htwo)
    exact_mod_cast hle
  have : Nontrivial (Projectivization K (L ⧸ LieAlgebra.center K L)) := by
    rw [← ENat.one_lt_card_iff_nontrivial]
    exact lt_of_lt_of_le (by norm_num) hcard3
  have hvc2 : (nonCommutingGraph K L).IsVertexConnected 2 := by
    rw [SimpleGraph.isVertexConnected_two_iff]
    refine ⟨hcard3, connected_nonCommutingGraph K L, fun v hcut ↦ ?_⟩
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hcut
    obtain ⟨u, w, huv, hwv, _, hwalk⟩ := hcut
    by_cases hadj : (nonCommutingGraph K L).Adj u w
    · have hv := hwalk (SimpleGraph.Walk.cons hadj .nil)
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with h1 | h2
      · exact huv h1.symm
      · exact hwv h2.symm
    have hex_adj : ∀ z : Projectivization K (L ⧸ LieAlgebra.center K L), z ≠ v →
        ∃ z' : Projectivization K (L ⧸ LieAlgebra.center K L),
          z' ≠ v ∧ (nonCommutingGraph K L).Adj z z' := by
      intro z hzv_ne
      by_cases hzv : (nonCommutingGraph K L).Adj z v
      · set xz := liftQuotVertex K L z
        set xv := liftQuotVertex K L v
        have hsumZ : xz + xv ∉ LieAlgebra.center K L := by
          intro hZ
          have := (mem_center_iff K L).mp hZ xz
          rw [add_lie, lie_self, zero_add, ← lie_skew, neg_eq_zero] at this
          exact hzv this
        let p := nonCommutingVertex K L (xz + xv) hsumZ
        have hp_ne_v : p ≠ v := by
          intro hpv
          have heq : p = nonCommutingVertex K L xv (liftQuotVertex_notMem_center K L v) :=
            hpv.trans (nonCommutingVertex_liftQuotVertex K L v).symm
          rw [nonCommutingVertex_eq_iff] at heq
          obtain ⟨c, hc⟩ := heq
          have := (mem_center_iff K L).mp hc xv
          rw [sub_lie, add_lie, lie_self, add_zero, smul_lie, lie_self, smul_zero, sub_zero]
            at this
          exact hzv this
        refine ⟨p, hp_ne_v, ?_⟩
        rw [← nonCommutingVertex_liftQuotVertex K L z, nonCommutingGraph_adj_vertex, lie_add,
          lie_self, zero_add]
        exact hzv
      · obtain ⟨z', hzz'⟩ := exists_adj_of_vertex K L z
        exact ⟨z', fun h ↦ hzv (h ▸ hzz'), hzz'⟩
    obtain ⟨u', hu'v, huu'⟩ := hex_adj u huv
    obtain ⟨w', hw'v, hww'⟩ := hex_adj w hwv
    by_cases hu'w : (nonCommutingGraph K L).Adj u' w
    · have hv := hwalk (SimpleGraph.Walk.cons huu' (SimpleGraph.Walk.cons hu'w .nil))
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with h1 | h2 | h3
      · exact huv h1.symm
      · exact hu'v h2.symm
      · exact hwv h3.symm
    by_cases huw' : (nonCommutingGraph K L).Adj u w'
    · have hv := hwalk (SimpleGraph.Walk.cons huw' (SimpleGraph.Walk.cons hww'.symm .nil))
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with h1 | h2 | h3
      · exact huv h1.symm
      · exact hw'v h2.symm
      · exact hwv h3.symm
    have h1 : ⁅liftQuotVertex K L u', liftQuotVertex K L w⁆ = 0 := by
      by_contra hne; exact hu'w hne
    have h2 : ⁅liftQuotVertex K L u, liftQuotVertex K L w'⁆ = 0 := by
      by_contra hne; exact huw' hne
    set z := liftQuotVertex K L u' + liftQuotVertex K L w'
    have hzZ : z ∉ LieAlgebra.center K L := by
      intro hzZ
      have hzc := (mem_center_iff K L).mp hzZ (liftQuotVertex K L u)
      have h2' : ⁅liftQuotVertex K L w', liftQuotVertex K L u⁆ = 0 := by
        rw [← lie_skew, h2, neg_zero]
      rw [add_lie, h2', add_zero, ← lie_skew, neg_eq_zero] at hzc
      exact huu' hzc
    let p := nonCommutingVertex K L z hzZ
    have hup : (nonCommutingGraph K L).Adj u p := by
      rw [← nonCommutingVertex_liftQuotVertex K L u, nonCommutingGraph_adj_vertex, lie_add, h2,
        add_zero]
      exact huu'
    have hpw : (nonCommutingGraph K L).Adj p w := by
      rw [← nonCommutingVertex_liftQuotVertex K L w, nonCommutingGraph_adj_vertex, add_lie, h1,
        zero_add]
      exact hww'.symm
    by_cases hpv : p ≠ v
    · have hv := hwalk (SimpleGraph.Walk.cons hup (SimpleGraph.Walk.cons hpw .nil))
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with h1 | h2 | h3
      · exact huv h1.symm
      · exact hpv h2.symm
      · exact hwv h3.symm
    · push Not at hpv
      have hp_eq : nonCommutingVertex K L z hzZ =
          nonCommutingVertex K L (liftQuotVertex K L v) (liftQuotVertex_notMem_center K L v) :=
        hpv.trans (nonCommutingVertex_liftQuotVertex K L v).symm
      rw [nonCommutingVertex_eq_iff] at hp_eq
      obtain ⟨c, hc⟩ := hp_eq
      have huxv : ⁅liftQuotVertex K L u, liftQuotVertex K L v⁆ ≠ 0 := by
        have hzc := (mem_center_iff K L).mp hc (liftQuotVertex K L u)
        have h2' : ⁅liftQuotVertex K L w', liftQuotVertex K L u⁆ = 0 := by
          rw [← lie_skew, h2, neg_zero]
        rw [sub_lie, smul_lie, add_lie, h2', add_zero, sub_eq_zero] at hzc
        intro h0
        have h0' : ⁅liftQuotVertex K L v, liftQuotVertex K L u⁆ = 0 := by
          rw [← lie_skew, h0, neg_zero]
        rw [h0', smul_zero, ← lie_skew, neg_eq_zero] at hzc
        exact huu' hzc
      have huxw : ⁅liftQuotVertex K L u, liftQuotVertex K L w⁆ = 0 := by
        by_contra hne; exact hadj hne
      have hqZ : liftQuotVertex K L u + liftQuotVertex K L v ∉ LieAlgebra.center K L := by
        intro hZ
        have := (mem_center_iff K L).mp hZ (liftQuotVertex K L u)
        rw [add_lie, lie_self, zero_add, ← lie_skew, neg_eq_zero] at this
        exact huxv this
      let q := nonCommutingVertex K L (liftQuotVertex K L u + liftQuotVertex K L v) hqZ
      have hqv : q ≠ v := by
        intro hqv
        have heq : q = nonCommutingVertex K L (liftQuotVertex K L v)
            (liftQuotVertex_notMem_center K L v) :=
          hqv.trans (nonCommutingVertex_liftQuotVertex K L v).symm
        rw [nonCommutingVertex_eq_iff] at heq
        obtain ⟨d, hd⟩ := heq
        have := (mem_center_iff K L).mp hd (liftQuotVertex K L v)
        rw [sub_lie, add_lie, lie_self, add_zero, smul_lie, lie_self, smul_zero, sub_zero] at this
        exact huxv this
      have huq : (nonCommutingGraph K L).Adj u q := by
        rw [← nonCommutingVertex_liftQuotVertex K L u, nonCommutingGraph_adj_vertex, lie_add,
          lie_self, zero_add]
        exact huxv
      have hqw : (nonCommutingGraph K L).Adj q w := by
        rw [← nonCommutingVertex_liftQuotVertex K L w, nonCommutingGraph_adj_vertex, add_lie,
          huxw, zero_add]
        have hzc := (mem_center_iff K L).mp hc (liftQuotVertex K L w)
        rw [sub_lie, smul_lie, add_lie, h1, zero_add, sub_eq_zero] at hzc
        intro h0
        rw [h0, smul_zero] at hzc
        exact hww'.symm hzc
      have hv := hwalk (SimpleGraph.Walk.cons huq (SimpleGraph.Walk.cons hqw .nil))
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with h1 | h2 | h3
      · exact huv h1.symm
      · exact hqv h2.symm
      · exact hwv h3.symm
  have h2le : (2 : ℕ∞) ≤ (nonCommutingGraph K L).vertexConnectivity := by
    have := (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity 2).mp hvc2
    simpa using this
  exact lt_of_lt_of_le (by norm_num) h2le

end SectionTwoBasic

end Papers.arxiv_2505_00726

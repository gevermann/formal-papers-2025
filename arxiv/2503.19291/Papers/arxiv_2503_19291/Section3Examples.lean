module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Huynh Thao Nhi, Huynh Viet Khanh,
   "Lie Algebras of Skew-Symmetric Elements in Simple Leavitt path algebras", arXiv:2503.19291,
   https://arxiv.org/abs/2503.19291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.GraphAlgebra.OrderIdeal
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.SimpleRing.Basic
public import Papers.arxiv_2503_19291.Section3Main

import Mathlib.Data.Int.Interval

/-!
# Locally Finite Simple Leavitt Path Algebra Counterexamples ($A_{\mathbb{Z}}$)

This module formalizes locally finite algebras and the bi-infinite line graph $A_{\mathbb{Z}}$
(`IntLineQuiver`) resolving Herstein's question in the locally finite setting at the end of
Section 3 of *Lie Algebras of Skew-Symmetric Elements in Simple Leavitt path algebras*
(`arXiv:2503.19291`), proved under standard Lean axioms:

1. **Locally finite algebras**:
   `IsLocallyFiniteAlgebra R A` and `isLocallyFiniteAlgebra_iff`.
2. **The bi-infinite line quiver $A_{\mathbb{Z}}$ (`IntLineQuiver`)**:
   $\mathbb{Z}$-indexed vertices $v_i$ with arrows $v_i \to v_{i + 1}$, shown to be acyclic
   (`not_hasCycle_intLineQuiver`), to have only `∅` and `Set.univ` as hereditary saturated vertex
   subsets (`Quiver.IsHereditarySaturated`,
   `hereditary_and_saturated_eq_empty_or_univ_intLineQuiver`), and to have balance-span vectors of
   support size at least `2` (`two_le_card_support_of_mem_bSpan_intLine`).
3. **Matrix units, simplicity, local finiteness, and first-kind involution**:
   Matrix units `intMatrixUnit K i j` of `LeavittPathAlgebra K IntLineQuiver`, proving that
   `LeavittPathAlgebra K IntLineQuiver` is a simple (`isSimpleRing_leavitt_intLineQuiver`), locally
   finite (`instIsLocallyFiniteAlgebraIntLine`), infinite-dimensional
   (`not_moduleFinite_leavitt_intLineQuiver`) $K$-algebra with trivial center and involution of the
   first kind (`isInvolutionFirstKind_leavitt_intLineQuiver`) over every field $K$.
4. **Characteristic-`2` counterexamples**:
   Over any field $K$ of characteristic `2` (instantiated concretely on `ZMod 2`), every vertex
   idempotent $v_u$ lies in $\mathbf{K}_{\mathcal{L}} \setminus
   [\mathbf{K}_{\mathcal{L}}, \mathbf{K}_{\mathcal{L}}]$, yielding a simple, locally finite Leavitt
   path algebra with $\mathbf{K}_{\mathcal{L}} \neq
   [\mathbf{K}_{\mathcal{L}}, \mathbf{K}_{\mathcal{L}}]$
   (`exists_simple_locallyFinite_leavitt_skew_ne_lieBracket`).

## Main declarations

* `Papers.arxiv_2503_19291.IsLocallyFiniteAlgebra`,
  `Papers.arxiv_2503_19291.IntLineQuiver`,
  `Papers.arxiv_2503_19291.not_hasCycle_intLineQuiver`,
  `Papers.arxiv_2503_19291.hereditary_and_saturated_eq_empty_or_univ_intLineQuiver`,
  `Papers.arxiv_2503_19291.two_le_card_support_of_mem_bSpan_intLine`,
  `Papers.arxiv_2503_19291.intMatrixUnit`,
  `Papers.arxiv_2503_19291.isSimpleRing_leavitt_intLineQuiver`,
  `Papers.arxiv_2503_19291.isInvolutionFirstKind_leavitt_intLineQuiver`,
  `Papers.arxiv_2503_19291.instIsLocallyFiniteAlgebraIntLine`,
  `Papers.arxiv_2503_19291.not_moduleFinite_leavitt_intLineQuiver`,
  `Papers.arxiv_2503_19291.leavittVertex_mem_skew_notMem_lieBracket_intLine`,
  `Papers.arxiv_2503_19291.intLine_vertex_skew_not_exists_balanced_decomp`,
  `Papers.arxiv_2503_19291.intLine_simple_locallyFinite_skew_ne_lieBracket`,
  `Papers.arxiv_2503_19291.exists_simple_locallyFinite_leavitt_skew_ne_lieBracket`,
  `Papers.arxiv_2503_19291.zmod2_intLine_counterexample`.

## Source correspondence

* Section 1 (`Question 1`, hereditary and saturated vertex sets): `Quiver.IsHereditarySaturated`
  (`PaperLib.Algebra.GraphAlgebra.OrderIdeal`), `isInvolutionFirstKind_leavitt_intLineQuiver`.
* Section 3, final Proposition ($A_{\mathbb{Z}}$ locally finite simple Leavitt path algebra in
  characteristic `2`): `IsLocallyFiniteAlgebra`, `IntLineQuiver`,
  `hereditary_and_saturated_eq_empty_or_univ_intLineQuiver`,
  `two_le_card_support_of_mem_bSpan_intLine`, `isSimpleRing_leavitt_intLineQuiver`,
  `instIsLocallyFiniteAlgebraIntLine`, `leavittVertex_mem_skew_notMem_lieBracket_intLine`,
  `intLine_simple_locallyFinite_skew_ne_lieBracket`,
  `exists_simple_locallyFinite_leavitt_skew_ne_lieBracket`.

## Formalization Notes

* `intLine_vertex_skew_not_exists_balanced_decomp`: witnesses on the simple locally finite algebra
  `LeavittPathAlgebra K IntLineQuiver` ($L_K(A_{\mathbb{Z}})$) in characteristic `2` that vertex
  idempotents belong to $\mathbf{K}_{\mathcal{L}}$ without admitting a balanced diagonal
  decomposition.
-/

@[expose] public section

namespace Papers.arxiv_2503_19291

open Quiver

universe u v w

/-! ### 1. Locally finite algebras, hereditary/saturated sets, and $A_{\mathbb{Z}}$ -/

/-- A (possibly non-unital) `R`-algebra `A` is *locally finite* if every finite subset `s ⊆ A`
generates a finitely generated `R`-module `NonUnitalAlgebra.adjoin R s`. -/
class IsLocallyFiniteAlgebra (R : Type*) (A : Type*) [CommSemiring R] [NonUnitalSemiring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] : Prop where
  /-- Every finite subset generates a finitely generated `R`-subalgebra. -/
  finite_adjoin : ∀ s : Set A, s.Finite → Module.Finite R (NonUnitalAlgebra.adjoin R s)

theorem isLocallyFiniteAlgebra_iff (R : Type*) (A : Type*) [CommSemiring R] [NonUnitalSemiring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    IsLocallyFiniteAlgebra R A ↔
      ∀ s : Set A, s.Finite → Module.Finite R (NonUnitalAlgebra.adjoin R s) :=
  ⟨fun h ↦ h.finite_adjoin, fun h ↦ ⟨h⟩⟩

/-- The bi-infinite directed line quiver $A_{\mathbb{Z}}$ with vertex set indexed by $\mathbb{Z}$
and a single arrow $v_i \to v_{i + 1}$ for each $i \in \mathbb{Z}$. -/
@[ext]
structure IntLineQuiver : Type where
  /-- Integer index of a vertex $v_i \in (A_{\mathbb{Z}})^0$. -/
  idx : ℤ
  deriving DecidableEq

/-- Quiver structure on `IntLineQuiver` ($A_{\mathbb{Z}}$) with arrows `v_i ⟶ v_{i + 1}`. -/
instance instQuiverIntLineQuiver : Quiver.{0} IntLineQuiver where
  Hom u v := PLift (v.idx = u.idx + 1)

/-- Vertex $v_i$ of `IntLineQuiver` at coordinate `i : ℤ`. -/
abbrev intVertex (i : ℤ) : IntLineQuiver := ⟨i⟩

/-- Unique arrow $v_i \to v_{i + 1}$ of `IntLineQuiver`. -/
abbrev intEdge (i : ℤ) : intVertex i ⟶ intVertex (i + 1) := ⟨rfl⟩

@[simp] theorem intVertex_idx (i : ℤ) : (intVertex i).idx = i := rfl

/-- At most one arrow exists between any two vertices of `IntLineQuiver`. -/
instance instSubsingletonHomIntLine (u v : IntLineQuiver) : Subsingleton (u ⟶ v) :=
  ⟨fun ⟨h₁⟩ ⟨h₂⟩ ↦ congrArg PLift.up (Subsingleton.elim h₁ h₂)⟩

theorem intLine_path_idx_eq {u v : IntLineQuiver} (p : Path u v) :
    v.idx = u.idx + p.length := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [e.down, ih, Path.length_cons]
    push_cast; ring

/-- `IntLineQuiver` ($A_{\mathbb{Z}}$) has no directed cycles. -/
theorem not_hasCycle_intLineQuiver : ¬ HasCycle IntLineQuiver := by
  rw [hasCycle_iff_exists_length_pos]
  rintro ⟨u, c, hc⟩
  have h := intLine_path_idx_eq c
  omega

/-- At most one directed path exists between any two vertices of `IntLineQuiver`. -/
instance instSubsingletonPathIntLine (u v : IntLineQuiver) : Subsingleton (Path u v) := by
  refine ⟨fun p₁ p₂ ↦ ?_⟩
  induction p₁ with
  | nil =>
    have h := intLine_path_idx_eq p₂
    exact (Path.eq_nil_of_length_zero p₂ (by omega)).symm
  | cons p₁ e₁ ih =>
    rename_i b c
    obtain ⟨d, p₂', e₂, rfl⟩ : ∃ (d : IntLineQuiver) (p₂' : Path u d) (e₂ : d ⟶ c),
        p₂ = p₂'.cons e₂ := by
      cases p₂ with
      | nil =>
        have h1 := intLine_path_idx_eq (p₁.cons e₁)
        rw [Path.length_cons] at h1; omega
      | cons p₂' e₂ => exact ⟨_, p₂', e₂, rfl⟩
    have hbd : b = d := IntLineQuiver.ext (by have := e₁.down; have := e₂.down; omega)
    subst hbd
    rw [Subsingleton.elim e₁ e₂, ih p₂']

/-- Outgoing star of every vertex `u : IntLineQuiver` has a unique element `⟨v_{u + 1}, e_u⟩`. -/
instance instUniqueStarIntLine (u : IntLineQuiver) : Unique (Star u) where
  default := ⟨intVertex (u.idx + 1), ⟨rfl⟩⟩
  uniq := fun ⟨v₁, e₁⟩ ↦ by
    have hv : v₁ = intVertex (u.idx + 1) := IntLineQuiver.ext e₁.down
    subst hv
    exact congrArg (Sigma.mk _) (Subsingleton.elim e₁ ⟨rfl⟩)

/-- Every vertex of `IntLineQuiver` is regular (out-degree `1`). -/
theorem isRegularVertex_intLine (u : IntLineQuiver) : IsRegularVertex u :=
  ⟨⟨default⟩, Finite.of_subsingleton⟩

/-- The only hereditary and saturated vertex subsets of `IntLineQuiver` ($A_{\mathbb{Z}}$) are
`∅` and `Set.univ`. -/
theorem hereditary_and_saturated_eq_empty_or_univ_intLineQuiver (H : Set IntLineQuiver) :
    IsHereditarySaturated H ↔ H = ∅ ∨ H = Set.univ := by
  constructor
  · rintro ⟨hher, hsat⟩
    by_cases hemp : H = ∅
    · exact Or.inl hemp
    · right
      obtain ⟨⟨i₀⟩, hi₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      have hfwd : ∀ d : ℕ, intVertex (i₀ + d) ∈ H := by
        intro d
        induction d with
        | zero => simpa using hi₀
        | succ d ih =>
          have hstep : intVertex (i₀ + (d + 1 : ℕ)) = intVertex ((i₀ + d) + 1) := by
            congr 1; push_cast; ring
          rw [hstep]
          exact hher.mem_of_hom ih (intEdge (i₀ + d))
      have hbwd : ∀ d : ℕ, intVertex (i₀ - d) ∈ H := by
        intro d
        induction d with
        | zero => simpa using hi₀
        | succ d ih =>
          refine hsat (isRegularVertex_intLine _) fun ⟨w, e⟩ ↦ ?_
          have hw : w = intVertex (i₀ - d) :=
            IntLineQuiver.ext (by have := e.down; dsimp at *; omega)
          dsimp only; rwa [hw]
      ext ⟨j⟩
      simp only [Set.mem_univ, iff_true]
      change intVertex j ∈ H
      by_cases hij : i₀ ≤ j
      · have hj : intVertex j = intVertex (i₀ + (j - i₀).toNat) := by
          congr 1; rw [Int.toNat_of_nonneg (by omega)]; ring
        rw [hj]; exact hfwd _
      · have hj : intVertex j = intVertex (i₀ - (i₀ - j).toNat) := by
          congr 1; rw [Int.toNat_of_nonneg (by omega)]; omega
        rw [hj]; exact hbwd _
  · rintro (rfl | rfl)
    · exact isHereditarySaturated_empty
    · exact isHereditarySaturated_univ

/-! ### 2. Balance span, matrix units, simplicity, and local finiteness of $L_K(A_{\mathbb{Z}})$ -/

section IntLineBalanceAndMatrixUnits

variable (K : Type w) [Field K]

/-- Balance vector formula on $A_{\mathbb{Z}}$:
$B_{v_i} = \varepsilon_{v_{i + 1}} - \varepsilon_{v_i}$. -/
theorem bVecR_intLine (i : ℤ) :
    bVecR K (intVertex i) =
      epsilonVecR K (intVertex (i + 1)) - epsilonVecR K (intVertex i) := by
  let _ : Fintype (Star (intVertex i)) := Fintype.ofSubsingleton default
  rw [bVecR_of_isRegularVertex K (intVertex i) (isRegularVertex_intLine (intVertex i)),
    Fintype.sum_unique]
  rfl

/-- Every nonzero vector $B \in \mathrm{span}_K \{B_v \mid v \in (A_{\mathbb{Z}})^0\}$ has at least
two nonzero coordinates (`2 ≤ B.support.card`). -/
theorem two_le_card_support_of_mem_bSpan_intLine {B : IntLineQuiver →₀ K}
    (hB : B ∈ bSpanSubmodule K IntLineQuiver) (hne : B ≠ 0) :
    2 ≤ B.support.card := by
  let totalSum : (IntLineQuiver →₀ K) →ₗ[K] K :=
    Finsupp.linearCombination K (fun _ ↦ (1 : K))
  have hsum_zero : ∀ z ∈ bSpanSubmodule K IntLineQuiver, totalSum z = 0 := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨u, rfl⟩
      have hu : u = intVertex u.idx := rfl
      rw [hu, bVecR_intLine, map_sub]
      simp [totalSum, epsilonVecR_def]
    · exact map_zero totalSum
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro r x _ hx; rw [map_smul, hx, smul_zero]
  have hB0 := hsum_zero B hB
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hB0
  simp only [smul_eq_mul, mul_one] at hB0
  have hne_supp : B.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  have h1 : 1 ≤ B.support.card := Finset.card_pos.mpr hne_supp
  by_contra hlt
  have hcard1 : B.support.card = 1 := by omega
  obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hcard1
  rw [hu₀, Finset.sum_singleton] at hB0
  have hmem : u₀ ∈ B.support := by rw [hu₀]; exact Finset.mem_singleton_self u₀
  exact (Finsupp.mem_support_iff.mp hmem) hB0

theorem epsilonVecR_notMem_bSpan_intLine (u : IntLineQuiver) :
    epsilonVecR K u ∉ bSpanSubmodule K IntLineQuiver := by
  intro hmem
  have hne : epsilonVecR K u ≠ 0 := by
    rw [epsilonVecR_def]
    exact Finsupp.single_ne_zero.mpr one_ne_zero
  have hcard := two_le_card_support_of_mem_bSpan_intLine K hmem hne
  have hsupp : (epsilonVecR K u).support = {u} := by
    ext w
    simp [epsilonVecR_def]
  rw [hsupp, Finset.card_singleton] at hcard
  omega

theorem leavittVertex_ne_zero_intLine (u : IntLineQuiver) :
    leavittVertex K u ≠ (0 : LeavittPathAlgebra K IntLineQuiver) := by
  intro h0
  have hmon : cohnToLeavitt K IntLineQuiver (cohnMonomial K ⟨u, ⟨u, Path.nil⟩, ⟨u, Path.nil⟩⟩) =
      leavittVertex K u := by
    rw [cohnMonomial_def, map_mul, cohnToLeavitt_cohnPath, cohnToLeavitt_cohnGhostPath,
      leavittPath_nil, leavittGhostPath_nil, leavittVertex_mul_self]
  have htr := congrArg (fun z ↦ (leavittTraceMap K IntLineQuiver z).1) h0
  rw [← hmon, leavittTraceMap_cohnToLeavitt, cohnTraceMap_cohnMonomial, monomialTraceRaw_diag,
    rawToTraceCodomain_apply, map_zero, Prod.fst_zero, Submodule.Quotient.mk_eq_zero] at htr
  exact epsilonVecR_notMem_bSpan_intLine K u htr

/-- Nontriviality of `LeavittPathAlgebra K IntLineQuiver`. -/
instance instNontrivialLeavittIntLine : Nontrivial (LeavittPathAlgebra K IntLineQuiver) :=
  ⟨⟨leavittVertex K (intVertex 0), 0, leavittVertex_ne_zero_intLine K (intVertex 0)⟩⟩

/-- Over any field `K` of characteristic `2` (`(2 : K) = 0`), every vertex idempotent $v_u$ of
$L_K(A_{\mathbb{Z}})$ lies in $\mathbf{K}_{\mathcal{L}} \setminus
[\mathbf{K}_{\mathcal{L}}, \mathbf{K}_{\mathcal{L}}]$ (and in fact outside $[\mathcal{L},
\mathcal{L}]$). -/
theorem leavittVertex_mem_skew_notMem_lieBracket_intLine (h2 : (2 : K) = 0) (u : IntLineQuiver) :
    leavittVertex K u ∈ skewSubmodule K (A := LeavittPathAlgebra K IntLineQuiver) ∧
    leavittVertex K u ∉
      lieBracketSubmodule K (⊤ : Submodule K (LeavittPathAlgebra K IntLineQuiver)) ∧
    leavittVertex K u ∉
      lieBracketSubmodule K
        (skewSubmodule K (A := LeavittPathAlgebra K IntLineQuiver)) := by
  have hskew : leavittVertex K u ∈ skewSubmodule K (A := LeavittPathAlgebra K IntLineQuiver) := by
    rw [mem_skewSubmodule_iff, star_leavittVertex]
    have h0 : (2 : K) • leavittVertex K u = 0 := by rw [h2, zero_smul]
    rw [two_smul] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hnot_top : leavittVertex K u ∉
      lieBracketSubmodule K (⊤ : Submodule K (LeavittPathAlgebra K IntLineQuiver)) := by
    rw [lieBracketSubmodule_top_eq_commutatorSubmodule,
      ← ker_leavittTraceMap_eq_commutatorSubmodule K IntLineQuiver, LinearMap.mem_ker]
    intro htr
    have hmon : cohnToLeavitt K IntLineQuiver (cohnMonomial K ⟨u, ⟨u, Path.nil⟩, ⟨u, Path.nil⟩⟩) =
        leavittVertex K u := by
      rw [cohnMonomial_def, map_mul, cohnToLeavitt_cohnPath, cohnToLeavitt_cohnGhostPath,
        leavittPath_nil, leavittGhostPath_nil, leavittVertex_mul_self]
    have h1 := congrArg Prod.fst htr
    rw [← hmon, leavittTraceMap_cohnToLeavitt, cohnTraceMap_cohnMonomial, monomialTraceRaw_diag,
      rawToTraceCodomain_apply, Prod.fst_zero, Submodule.Quotient.mk_eq_zero] at h1
    exact epsilonVecR_notMem_bSpan_intLine K u h1
  exact ⟨hskew, hnot_top, fun hmem ↦
    hnot_top (lieBracketSubmodule_mono K (le_top : skewSubmodule K ≤ ⊤) hmem)⟩

/-- On the simple locally finite Leavitt path algebra `LeavittPathAlgebra K IntLineQuiver` over any
field `K` with `(2 : K) = 0`, every vertex idempotent $v_u$ lies in
$\mathbf{K}_{L_K(A_{\mathbb{Z}})}$ yet admits no decomposition whose diagonal part satisfies
$\sum a_i \varepsilon_{r(p_i)} \in \mathrm{span}_K \{B_v\}$. -/
theorem intLine_vertex_skew_not_exists_balanced_decomp (h2 : (2 : K) = 0) (u : IntLineQuiver) :
    leavittVertex K u ∈
      skewSubmodule K (A := LeavittPathAlgebra K IntLineQuiver) ∧
    ¬ ∃ (k l m : ℕ) (mLen : Fin m → ℕ) (a : Fin k → K) (b : Fin l → K)
        (c : ∀ i : Fin m, Fin (mLen i) → K)
        (p : Fin k → TauCeti.Quiver.TotalPath IntLineQuiver)
        (wt : Fin l → IntLineQuiver) (t q : ∀ i : Fin l, TotalPathTo (wt i))
        (yP : ∀ i : Fin m, Fin (mLen i) → PosClPath IntLineQuiver)
        (xP : ∀ (i : Fin m) (j : Fin (mLen i)), TotalPathTo (yP i j).1.1),
        (∑ i : Fin k, a i • epsilonVecR K (p i).2.1 ∈ bSpanSubmodule K IntLineQuiver) ∧
        (∀ (i : Fin l) (u' : Path (wt i) (wt i)),
          (⟨(q i).1, wt i, (q i).2⟩ : TauCeti.Quiver.TotalPath IntLineQuiver) ≠
            ⟨(t i).1, wt i, (t i).2.comp u'⟩ ∧
          (⟨(t i).1, wt i, (t i).2⟩ : TauCeti.Quiver.TotalPath IntLineQuiver) ≠
            ⟨(q i).1, wt i, (q i).2.comp u'⟩) ∧
        (∀ i j i' j', ClPathEquiv (yP i j).1 (yP i' j').1 ↔ i = i') ∧
        leavittVertex K u =
          (∑ i : Fin k, a i • (leavittPath K (p i).2.2 * leavittGhostPath K (p i).2.2)) +
          (∑ i : Fin l, b i •
            (leavittPath K (t i).2 * leavittGhostPath K (q i).2 -
              leavittPath K (q i).2 * leavittGhostPath K (t i).2)) +
          (∑ i : Fin m, ∑ j : Fin (mLen i),
            c i j • (leavittPath K (xP i j).2 * leavittGhostPath K (yP i j).1.2 *
              leavittGhostPath K (xP i j).2 -
              leavittPath K (xP i j).2 * leavittPath K (yP i j).1.2 *
                leavittGhostPath K (xP i j).2)) :=
  leavittVertex_mem_skew_and_not_exists_balanced_decomp_of_notMem_bSpan K h2
    (epsilonVecR_notMem_bSpan_intLine K u)

/-- Target coordinate reached after `d` forward steps from `i` in `IntLineQuiver`. -/
abbrev intStepTarget (i : ℤ) : ℕ → ℤ
  | 0 => i
  | d + 1 => intStepTarget i d + 1

theorem intStepTarget_eq (i : ℤ) : ∀ d : ℕ, intStepTarget i d = i + d
  | 0 => by simp [intStepTarget]
  | d + 1 => by rw [intStepTarget, intStepTarget_eq i d]; push_cast; ring

/-- Canonical `d`-step directed path starting at `intVertex i` in `IntLineQuiver`. -/
abbrev intNatPath (i : ℤ) : ∀ d : ℕ, Path (intVertex i) (intVertex (intStepTarget i d))
  | 0 => Path.nil
  | d + 1 => (intNatPath i d).cons (intEdge (intStepTarget i d))

/-- Canonical unique directed path $v_i \to v_j$ in `IntLineQuiver` whenever `i ≤ j`. -/
def intPath (i j : ℤ) (hij : i ≤ j) : Path (intVertex i) (intVertex j) :=
  have heq : intStepTarget i (j - i).toNat = j := by
    rw [intStepTarget_eq, Int.toNat_of_nonneg (by omega)]; ring
  heq ▸ intNatPath i (j - i).toNat

private theorem leavittVertex_eq_edge_mul_ghostEdge_intLine (i : ℤ) :
    leavittVertex K (intVertex i) =
      leavittEdge K (intEdge i) * leavittGhostEdge K (intEdge i) := by
  let _ : Fintype (Star (intVertex i)) := Fintype.ofSubsingleton default
  rw [leavittVertex_eq_sum_leavittEdge_mul_leavittGhostEdge K (intVertex i)
    (isRegularVertex_intLine (intVertex i)), Fintype.sum_unique]
  rfl

private theorem leavittIntNatPath_mul_ghost (i : ℤ) :
    ∀ d : ℕ,
      leavittPath K (intNatPath i d) * leavittGhostPath K (intNatPath i d) =
        leavittVertex K (intVertex i)
  | 0 => by
    change leavittPath K (Path.nil : Path (intVertex i) (intVertex i)) *
      leavittGhostPath K (Path.nil : Path (intVertex i) (intVertex i)) = _
    rw [leavittPath_nil, leavittGhostPath_nil, leavittVertex_mul_self]
  | d + 1 => by
    change leavittPath K ((intNatPath i d).cons (intEdge (intStepTarget i d))) *
      leavittGhostPath K ((intNatPath i d).cons (intEdge (intStepTarget i d))) = _
    rw [leavittPath_cons, leavittGhostPath_cons, mul_assoc,
      ← mul_assoc (leavittEdge K _), ← leavittVertex_eq_edge_mul_ghostEdge_intLine K,
      ← cohnToLeavitt_cohnPath, ← cohnToLeavitt_cohnVertex, ← mul_assoc, ← map_mul,
      cohnPath_mul_cohnVertex, cohnToLeavitt_cohnPath, leavittIntNatPath_mul_ghost i d]

private theorem leavittPath_mul_ghostPath_self_intLine {u v : IntLineQuiver} (p : Path u v) :
    leavittPath K p * leavittGhostPath K p = leavittVertex K u := by
  have hidx := intLine_path_idx_eq p
  rcases u with ⟨i⟩
  rcases v with ⟨j⟩
  dsimp only at hidx
  have hnat : ∃ d : ℕ, j = intStepTarget i d :=
    ⟨(j - i).toNat, by rw [intStepTarget_eq, Int.toNat_of_nonneg (by omega)]; ring⟩
  obtain ⟨d, rfl⟩ := hnat
  rw [Subsingleton.elim p (intNatPath i d)]
  exact leavittIntNatPath_mul_ghost K i d

private theorem leavittGhostPath_mul_path_self_intLine {u v : IntLineQuiver} (p : Path u v) :
    leavittGhostPath K p * leavittPath K p = leavittVertex K v := by
  induction p with
  | nil => rw [leavittGhostPath_nil, leavittPath_nil, leavittVertex_mul_self]
  | cons p e ih =>
    rw [leavittGhostPath_cons, leavittPath_cons, mul_assoc,
      ← mul_assoc (leavittGhostPath K p), ih,
      ← cohnToLeavitt_cohnVertex, ← cohnToLeavitt_cohnEdge, ← map_mul,
      cohnVertex_mul_cohnEdge, cohnToLeavitt_cohnEdge, leavittGhostEdge_mul_leavittEdge_self]

/-- Canonical matrix unit $E_{i, j} := p_{i, \max(i, j)} p_{j, \max(i, j)}^*$ in
`LeavittPathAlgebra K IntLineQuiver`. -/
noncomputable def intMatrixUnit (i j : ℤ) : LeavittPathAlgebra K IntLineQuiver :=
  leavittPath K (intPath i (max i j) (le_max_left i j)) *
    leavittGhostPath K (intPath j (max i j) (le_max_right i j))

/-- Target-independence of `intMatrixUnit`: for any `w : IntLineQuiver` and paths
`p : v_i ⟶ w`, `q : v_j ⟶ w`, `leavittPath K p * leavittGhostPath K q = intMatrixUnit K i j`. -/
theorem leavittPath_mul_ghostPath_eq_intMatrixUnit {u v w : IntLineQuiver}
    (p : Path u w) (q : Path v w) :
    leavittPath K p * leavittGhostPath K q = intMatrixUnit K u.idx v.idx := by
  rcases u with ⟨i⟩
  rcases v with ⟨j⟩
  rcases w with ⟨k⟩
  have hik : i ≤ k := by have := intLine_path_idx_eq p; dsimp at this; omega
  have hjk : j ≤ k := by have := intLine_path_idx_eq q; dsimp at this; omega
  have hmk : max i j ≤ k := max_le hik hjk
  let pm := intPath i (max i j) (le_max_left i j)
  let qm := intPath j (max i j) (le_max_right i j)
  let r := intPath (max i j) k hmk
  have hp_eq : p = pm.comp r := Subsingleton.elim _ _
  have hq_eq : q = qm.comp r := Subsingleton.elim _ _
  rw [hp_eq, hq_eq, leavittPath_comp, leavittGhostPath_comp, mul_assoc,
    ← mul_assoc (leavittPath K r), leavittPath_mul_ghostPath_self_intLine K r,
    ← cohnToLeavitt_cohnPath, ← cohnToLeavitt_cohnVertex, ← mul_assoc, ← map_mul,
    cohnPath_mul_cohnVertex, cohnToLeavitt_cohnPath]
  rfl

@[simp] theorem intMatrixUnit_diag (i : ℤ) :
    intMatrixUnit K i i = leavittVertex K (intVertex i) := by
  have h := leavittPath_mul_ghostPath_eq_intMatrixUnit K
    (Path.nil : Path (intVertex i) (intVertex i)) Path.nil
  rw [leavittPath_nil, leavittGhostPath_nil, leavittVertex_mul_self] at h
  exact h.symm

/-- Matrix multiplication identity `E_{i, j} * E_{k, l} = δ_{j, k} E_{i, l}` in
`LeavittPathAlgebra K IntLineQuiver`. -/
@[simp] theorem intMatrixUnit_mul (i j k l : ℤ) :
    intMatrixUnit K i j * intMatrixUnit K k l =
      if j = k then intMatrixUnit K i l else 0 := by
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    let M := max (max i j) l
    have hiM : i ≤ M := (le_max_left i j).trans (le_max_left _ l)
    have hjM : j ≤ M := (le_max_right i j).trans (le_max_left _ l)
    have hlM : l ≤ M := le_max_right _ l
    have hL := (leavittPath_mul_ghostPath_eq_intMatrixUnit K
      (intPath i M hiM) (intPath j M hjM)).symm
    have hR := (leavittPath_mul_ghostPath_eq_intMatrixUnit K
      (intPath j M hjM) (intPath l M hlM)).symm
    have hOut := leavittPath_mul_ghostPath_eq_intMatrixUnit K
      (intPath i M hiM) (intPath l M hlM)
    dsimp only [intVertex_idx] at hL hR hOut
    rw [hL, hR, mul_assoc, ← mul_assoc (leavittGhostPath K (intPath j M hjM)),
      leavittGhostPath_mul_path_self_intLine,
      ← cohnToLeavitt_cohnPath, ← cohnToLeavitt_cohnVertex, ← mul_assoc, ← map_mul,
      cohnPath_mul_cohnVertex, cohnToLeavitt_cohnPath, hOut]
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hjk)]
    have hR : intMatrixUnit K i j * leavittVertex K (intVertex j) = intMatrixUnit K i j := by
      rw [intMatrixUnit, mul_assoc, ← cohnToLeavitt_cohnGhostPath, ← cohnToLeavitt_cohnVertex,
        ← map_mul, cohnGhostPath_mul_cohnVertex, cohnToLeavitt_cohnGhostPath]
    have hL : leavittVertex K (intVertex k) * intMatrixUnit K k l = intMatrixUnit K k l := by
      rw [intMatrixUnit, ← mul_assoc, ← cohnToLeavitt_cohnVertex, ← cohnToLeavitt_cohnPath,
        ← map_mul, cohnVertex_mul_cohnPath, cohnToLeavitt_cohnPath]
    have hv_ne : intVertex j ≠ intVertex k := fun heq ↦ hjk (congrArg IntLineQuiver.idx heq)
    rw [← hR, ← hL, mul_assoc, ← mul_assoc (leavittVertex K (intVertex j)),
      leavittVertex_mul_of_ne K hv_ne, zero_mul, mul_zero]

private theorem exists_finset_intMatrixUnit_sum (z : LeavittPathAlgebra K IntLineQuiver) :
    ∃ (F : Finset (ℤ × ℤ)) (c : ℤ × ℤ → K),
      z = ∑ x ∈ F, c x • intMatrixUnit K x.1 x.2 := by
  classical
  obtain ⟨a, rfl⟩ := cohnToLeavitt_surjective K IntLineQuiver z
  let S := ((cohnBasis K).repr a).support
  let π : GhostMonomialIndex IntLineQuiver → ℤ × ℤ := fun m ↦ (m.2.1.1.idx, m.2.2.1.idx)
  have hz : cohnToLeavitt K IntLineQuiver a =
      ∑ m ∈ S, ((cohnBasis K).repr a m) • intMatrixUnit K (π m).1 (π m).2 := by
    conv_lhs => rw [← (cohnBasis K).linearCombination_repr a]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, cohnBasis_apply, cohnMonomial_def, map_mul, cohnToLeavitt_cohnPath,
      cohnToLeavitt_cohnGhostPath, leavittPath_mul_ghostPath_eq_intMatrixUnit]
  refine ⟨S.image π, fun x ↦ ∑ m ∈ S.filter (fun m ↦ π m = x), (cohnBasis K).repr a m, ?_⟩
  rw [hz, ← Finset.sum_fiberwise_of_maps_to (g := π) (fun _ hm ↦ Finset.mem_image_of_mem π hm)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [(Finset.mem_filter.mp hm).2]

/-- **Simplicity of `LeavittPathAlgebra K IntLineQuiver`**:
over every field `K`, $L_K(A_{\mathbb{Z}})$ is a simple (non-unital) ring. -/
theorem isSimpleRing_leavitt_intLineQuiver :
    IsSimpleRing (LeavittPathAlgebra K IntLineQuiver) := by
  classical
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ ?_
  rw [or_iff_not_imp_left]
  intro hI
  obtain ⟨z, hzI, hzne⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
  obtain ⟨F, c, hzc⟩ := exists_finset_intMatrixUnit_sum K z
  obtain ⟨x₀, hx₀F, hx₀_ne⟩ : ∃ x₀ ∈ F, c x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hzne (hzc.trans (Finset.sum_eq_zero fun x hx ↦ by rw [hall x hx, zero_smul]))
  have hall_units : ∀ (p q : ℤ) (r : K), r • intMatrixUnit K p q ∈ I := by
    intro p q r
    have hproj : intMatrixUnit K p x₀.1 * z * intMatrixUnit K x₀.2 q =
        c x₀ • intMatrixUnit K p q := by
      rw [hzc, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_eq_single x₀]
      · rw [mul_smul_comm, smul_mul_assoc, intMatrixUnit_mul,
          ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), intMatrixUnit_mul,
          ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
      · intro x _ hx
        rw [mul_smul_comm, smul_mul_assoc, intMatrixUnit_mul]
        by_cases h1 : x₀.1 = x.1
        · have h2 : x.2 ≠ x₀.2 := fun heq ↦ hx (Prod.ext h1.symm heq)
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn), intMatrixUnit_mul,
            ite_eq_right_iff.mpr (fun heq ↦ absurd heq h2), smul_zero]
        · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h1), zero_mul, smul_zero]
      · intro hn; exact absurd hx₀F hn
    have hc_mem : c x₀ • intMatrixUnit K p q ∈ I :=
      hproj ▸ I.mul_mem_right _ _ (I.mul_mem_left _ _ hzI)
    have hscale : ((r * (c x₀)⁻¹) • intMatrixUnit K p p) * (c x₀ • intMatrixUnit K p q) =
        r • intMatrixUnit K p q := by
      rw [smul_mul_smul_comm, intMatrixUnit_mul, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
        mul_assoc, inv_mul_cancel₀ hx₀_ne, mul_one]
    exact hscale ▸ I.mul_mem_left _ _ hc_mem
  refine eq_top_iff.mpr fun w _ ↦ ?_
  obtain ⟨Fw, cw, rfl⟩ := exists_finset_intMatrixUnit_sum K w
  have hsum_mem : ∀ (G : Finset (ℤ × ℤ)),
      (∑ x ∈ G, cw x • intMatrixUnit K x.1 x.2) ∈ I := by
    intro G
    induction G using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact I.zero_mem
    | insert x G hx ih =>
      rw [Finset.sum_insert hx]
      exact I.add_mem (hall_units x.1 x.2 (cw x)) ih
  exact hsum_mem Fw

/-- Over every field `K`, the center of `LeavittPathAlgebra K IntLineQuiver` is `{0}`, so its
standard involution is of the first kind. -/
theorem isInvolutionFirstKind_leavitt_intLineQuiver :
    IsInvolutionFirstKind K (LeavittPathAlgebra K IntLineQuiver) := by
  classical
  refine ⟨inferInstance, fun z hz ↦ ?_⟩
  obtain ⟨F, c, hzc⟩ := exists_finset_intMatrixUnit_sum K z
  let m : ℤ := ((∑ x ∈ F, x.1.natAbs : ℕ) : ℤ) + 1
  have hm_ne : ∀ x ∈ F, m ≠ x.1 := fun x hx ↦ by
    have hle : x.1.natAbs ≤ ∑ y ∈ F, y.1.natAbs :=
      Finset.single_le_sum (f := fun y : ℤ × ℤ ↦ y.1.natAbs) (fun _ _ ↦ Nat.zero_le _) hx
    dsimp only [m]
    omega
  have hkill : ∀ j : ℤ, z * intMatrixUnit K j j = 0 := fun j ↦ by
    have hleft : intMatrixUnit K j m * z = 0 := by
      rw [hzc, Finset.mul_sum]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [mul_smul_comm, intMatrixUnit_mul,
        ite_eq_right_iff.mpr (fun heq ↦ absurd heq (hm_ne x hx)), smul_zero]
    calc z * intMatrixUnit K j j
        = z * (intMatrixUnit K j m * intMatrixUnit K m j) := by
            rw [intMatrixUnit_mul, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
      _ = (z * intMatrixUnit K j m) * intMatrixUnit K m j := (mul_assoc _ _ _).symm
      _ = (intMatrixUnit K j m * z) * intMatrixUnit K m j := by rw [hz]
      _ = 0 := by rw [hleft, zero_mul]
  have hz0 : z = 0 := by
    let S := F.image Prod.snd
    have hid : z * (∑ j ∈ S, intMatrixUnit K j j) = z := by
      rw [hzc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single x.2]
      · rw [smul_mul_assoc, intMatrixUnit_mul, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
      · intro j _ hj
        rw [smul_mul_assoc, intMatrixUnit_mul,
          ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hj), smul_zero]
      · intro hn
        exact absurd (Finset.mem_image_of_mem Prod.snd hx) hn
    have hzero : z * (∑ j ∈ S, intMatrixUnit K j j) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j _ ↦ hkill j
    exact hid.symm.trans hzero
  rw [hz0, star_zero]

private noncomputable def intIntervalSubmodule (a b : ℤ) :
    Submodule K (LeavittPathAlgebra K IntLineQuiver) :=
  Submodule.span K (((Finset.Icc a b ×ˢ Finset.Icc a b : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).image
    (fun p ↦ intMatrixUnit K p.1 p.2))

private noncomputable def intIntervalSubalgebra (a b : ℤ) :
    NonUnitalSubalgebra K (LeavittPathAlgebra K IntLineQuiver) :=
  { intIntervalSubmodule K a b with
    mul_mem' := fun {x y} hx hy ↦ by
      change x * y ∈ intIntervalSubmodule K a b
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨p, hp, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨q, hq, rfl⟩
          rw [intMatrixUnit_mul]
          split_ifs with h
          · refine Submodule.subset_span ⟨(p.1, q.2), ?_, rfl⟩
            simp only [Finset.mem_coe, Finset.mem_product] at hp hq ⊢
            exact ⟨hp.1, hq.2⟩
          · exact Submodule.zero_mem _
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro y₁ y₂ _ _ h₁ h₂; rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
        · intro r y₁ _ h₁; rw [mul_smul_comm]; exact Submodule.smul_mem _ r h₁
      · rw [zero_mul]; exact Submodule.zero_mem _
      · intro x₁ x₂ _ _ h₁ h₂; rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
      · intro r x₁ _ h₁; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h₁ }

private theorem intIntervalSubalgebra_mono {a₁ b₁ a₂ b₂ : ℤ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    intIntervalSubalgebra K a₁ b₁ ≤ intIntervalSubalgebra K a₂ b₂ := by
  change intIntervalSubmodule K a₁ b₁ ≤ intIntervalSubmodule K a₂ b₂
  refine Submodule.span_mono (Set.image_mono fun p hp ↦ ?_)
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨ha.trans hp.1.1, hp.1.2.trans hb⟩, ⟨ha.trans hp.2.1, hp.2.2.trans hb⟩⟩

private theorem exists_mem_intIntervalSubalgebra (z : LeavittPathAlgebra K IntLineQuiver) :
    ∃ a b : ℤ, a ≤ b ∧ z ∈ intIntervalSubalgebra K a b := by
  obtain ⟨F, c, rfl⟩ := exists_finset_intMatrixUnit_sum K z
  induction F using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, by simp⟩
  | insert x F hx ih =>
    obtain ⟨a₀, b₀, hab₀, hF⟩ := ih
    let a := min a₀ (min x.1 x.2)
    let b := max b₀ (max x.1 x.2)
    have hab : a ≤ b := (min_le_left _ _).trans (hab₀.trans (le_max_left _ _))
    refine ⟨a, b, hab, ?_⟩
    rw [Finset.sum_insert hx]
    refine add_mem ?_ (intIntervalSubalgebra_mono K (min_le_left _ _) (le_max_left _ _) hF)
    change c x • intMatrixUnit K x.1 x.2 ∈ intIntervalSubmodule K a b
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, ?_, rfl⟩)
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨(min_le_right _ _).trans (min_le_left _ _),
        (le_max_left _ _).trans (le_max_right _ _)⟩,
      ⟨(min_le_right _ _).trans (min_le_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩⟩

/-- **Local finiteness of `LeavittPathAlgebra K IntLineQuiver`**:
over every field `K`, every finite subset of $L_K(A_{\mathbb{Z}})$ generates a finite-dimensional
$K$-subalgebra. -/
instance instIsLocallyFiniteAlgebraIntLine :
    IsLocallyFiniteAlgebra K (LeavittPathAlgebra K IntLineQuiver) where
  finite_adjoin s hs := by
    have hex : ∃ a b : ℤ, a ≤ b ∧ s ⊆ intIntervalSubalgebra K a b := by
      refine Set.Finite.induction_on s hs ⟨0, 0, le_rfl, Set.empty_subset _⟩ ?_
      rintro z t - - ⟨a₁, b₁, hab₁, ht⟩
      obtain ⟨a₂, b₂, hab₂, hz⟩ := exists_mem_intIntervalSubalgebra K z
      refine ⟨min a₁ a₂, max b₁ b₂, (min_le_left _ _).trans (hab₁.trans (le_max_left _ _)), ?_⟩
      rintro w (rfl | hw)
      · exact intIntervalSubalgebra_mono K (min_le_right _ _) (le_max_right _ _) hz
      · exact intIntervalSubalgebra_mono K (min_le_left _ _) (le_max_left _ _) (ht hw)
    obtain ⟨a, b, -, hsub⟩ := hex
    have hadj : (NonUnitalAlgebra.adjoin K s).toSubmodule ≤ intIntervalSubmodule K a b :=
      NonUnitalAlgebra.adjoin_le hsub
    have hfin_set :
        (((Finset.Icc a b ×ˢ Finset.Icc a b : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).image
          (fun p ↦ intMatrixUnit K p.1 p.2)).Finite :=
      (Finset.finite_toSet _).image _
    have hfin_W : Module.Finite K (intIntervalSubmodule K a b) :=
      Module.Finite.span_of_finite K hfin_set
    have hnoeth : IsNoetherian K (intIntervalSubmodule K a b) :=
      isNoetherian_of_isNoetherianRing_of_finite K (intIntervalSubmodule K a b)
    let U := ((NonUnitalAlgebra.adjoin K s).toSubmodule).comap (intIntervalSubmodule K a b).subtype
    have hU_fg : U.FG := IsNoetherian.noetherian U
    have hmap_U : U.map (intIntervalSubmodule K a b).subtype =
        (NonUnitalAlgebra.adjoin K s).toSubmodule := by
      rw [Submodule.map_comap_subtype, inf_eq_right]; exact hadj
    have hadj_fg : (NonUnitalAlgebra.adjoin K s).toSubmodule.FG := hmap_U ▸ hU_fg.map _
    exact Module.Finite.iff_fg.mpr hadj_fg

/-- `LeavittPathAlgebra K IntLineQuiver` is genuinely infinite-dimensional over `K`
(`¬ Module.Finite K`), demonstrating that its local finiteness is non-trivial. -/
theorem not_moduleFinite_leavitt_intLineQuiver :
    ¬ Module.Finite K (LeavittPathAlgebra K IntLineQuiver) := by
  intro hfin
  have hli : LinearIndependent K (fun i : ℤ ↦ leavittVertex K (intVertex i)) := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    have hmul : leavittVertex K (intVertex i) *
        (∑ j ∈ s, c j • leavittVertex K (intVertex j)) = 0 := by rw [hsum, mul_zero]
    rw [Finset.mul_sum, Finset.sum_eq_single i] at hmul
    · rw [mul_smul_comm, leavittVertex_mul_self] at hmul
      exact (smul_eq_zero.mp hmul).resolve_right (leavittVertex_ne_zero_intLine K (intVertex i))
    · intro j _ hji
      have hv_ne : intVertex i ≠ intVertex j := fun heq ↦ hji (congrArg IntLineQuiver.idx heq).symm
      rw [mul_smul_comm, leavittVertex_mul_of_ne K hv_ne, smul_zero]
    · intro hn; exact absurd hi hn
  have _ : Module.Finite K (LeavittPathAlgebra K IntLineQuiver) := hfin
  exact Infinite.not_finite hli.finite

/-- **Locally finite simple Leavitt path algebra counterexample in characteristic `2`**:
for any field `K` with `ringChar K = 2`, `LeavittPathAlgebra K IntLineQuiver` is a simple,
locally finite (and infinite-dimensional) $K$-algebra satisfying
$\mathbf{K}_{\mathcal{L}} \neq [\mathbf{K}_{\mathcal{L}}, \mathbf{K}_{\mathcal{L}}]$. -/
theorem intLine_simple_locallyFinite_skew_ne_lieBracket (hchar : ringChar K = 2) :
    IsSimpleRing (LeavittPathAlgebra K IntLineQuiver) ∧
    IsLocallyFiniteAlgebra K (LeavittPathAlgebra K IntLineQuiver) ∧
    skewSubmodule K (A := LeavittPathAlgebra K IntLineQuiver) ≠
      lieBracketSubmodule K
        (skewSubmodule K (A := LeavittPathAlgebra K IntLineQuiver)) := by
  refine ⟨isSimpleRing_leavitt_intLineQuiver K, inferInstance, fun heq ↦ ?_⟩
  have h2 : (2 : K) = 0 := @CharTwo.two_eq_zero K _ (ringChar.of_eq hchar)
  obtain ⟨hskew, -, hnot_lie⟩ :=
    leavittVertex_mem_skew_notMem_lieBracket_intLine K h2 (intVertex 0)
  rw [heq] at hskew
  exact hnot_lie hskew

/-- There exist a field `K` (`ZMod 2`), a directed graph `E` (`IntLineQuiver`), and its Leavitt
path algebra `LeavittPathAlgebra K E` which is a simple, locally finite $K$-algebra satisfying
$\mathbf{K}_{\mathcal{L}} \neq [\mathbf{K}_{\mathcal{L}}, \mathbf{K}_{\mathcal{L}}]$. -/
theorem exists_simple_locallyFinite_leavitt_skew_ne_lieBracket :
    ∃ (K : Type) (_ : Field K) (E : Type) (_ : Quiver.{0} E),
      IsSimpleRing (LeavittPathAlgebra K E) ∧
      IsLocallyFiniteAlgebra K (LeavittPathAlgebra K E) ∧
      skewSubmodule K (A := LeavittPathAlgebra K E) ≠
        lieBracketSubmodule K (skewSubmodule K (A := LeavittPathAlgebra K E)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨ZMod 2, inferInstance, IntLineQuiver, inferInstance, ?_⟩
  exact intLine_simple_locallyFinite_skew_ne_lieBracket (ZMod 2) (ZMod.ringChar_zmod_n 2)

/-- Concrete instantiation of `intLine_simple_locallyFinite_skew_ne_lieBracket` over `ZMod 2`. -/
theorem zmod2_intLine_counterexample :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    IsSimpleRing (LeavittPathAlgebra (ZMod 2) IntLineQuiver) ∧
    IsInvolutionFirstKind (ZMod 2) (LeavittPathAlgebra (ZMod 2) IntLineQuiver) ∧
    IsLocallyFiniteAlgebra (ZMod 2) (LeavittPathAlgebra (ZMod 2) IntLineQuiver) ∧
    ¬ Module.Finite (ZMod 2) (LeavittPathAlgebra (ZMod 2) IntLineQuiver) ∧
    skewSubmodule (ZMod 2) (A := LeavittPathAlgebra (ZMod 2) IntLineQuiver) ≠
      lieBracketSubmodule (ZMod 2)
        (skewSubmodule (ZMod 2) (A := LeavittPathAlgebra (ZMod 2) IntLineQuiver)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨h1, h2, h3⟩ :=
    intLine_simple_locallyFinite_skew_ne_lieBracket (ZMod 2) (ZMod.ringChar_zmod_n 2)
  exact ⟨h1, isInvolutionFirstKind_leavitt_intLineQuiver (ZMod 2), h2,
    not_moduleFinite_leavitt_intLineQuiver (ZMod 2), h3⟩

end IntLineBalanceAndMatrixUnits

end Papers.arxiv_2503_19291

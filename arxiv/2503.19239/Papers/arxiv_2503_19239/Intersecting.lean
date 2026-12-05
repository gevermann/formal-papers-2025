module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Liao, Hong Liu, Guiying Yan,
   "Isodiametric inequality for vector spaces", arXiv:2503.19239,
   https://arxiv.org/abs/2503.19239. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.FranklWilson
public import Papers.arxiv_2503_19239.MetricSpace
public import Papers.arxiv_2503_19239.Preliminaries

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Cross-Intersecting Layers, Vector-Space EKR, Slice Bound, and the `n = d + 1` Case

Formalization of Lemma 2.5 (`\label{lem:equivform}`), Theorem 2.6 (`\label{EKRVEC}`), the key
slice inequality `\eqref{eq:slice}`, and the $n = d + 1$ case of Theorem 1.2 (`\label{main_thm}`)
from Jiaqi Liao, Hong Liu, and Guiying Yan, *Isodiametric inequality for vector spaces*
(`main.tex`), under standard Lean axioms.

## Main declarations

- **Diameter-to-intersection bridge (`\label{lem:equivform}`, `namespace Submodule`)**:
  - `Submodule.isCrossIntersecting_dimSlice_of_subspaceDiam_le`,
    `Submodule.isCrossIntersecting_dimSlice_of_subspaceDiam_eq`: cross-intersecting property of
    dimension slices $\mathcal{F}(i)$ and $\mathcal{F}(j)$ under $\mathrm{diam}(\mathcal{F}) \le d$
    and $\mathrm{diam}(\mathcal{F}) = d$.
  - `Submodule.isSIntersecting_dimSlice_of_subspaceDiam_le`:
    $(k - \lfloor d/2 \rfloor)$-intersecting property of each slice $\mathcal{F}(k)$.
  - `Submodule.le_of_mem_dimSlice_of_subspaceDiam_le`: forced inclusion $X \le Y$ whenever
    $X \in \mathcal{F}(i)$, $Y \in \mathcal{F}(j)$, and $i + d \le j + 1$.
- **Vector-space Erdős–Ko–Rado and slice bound (`\label{EKRVEC}`, `\eqref{eq:slice}`)**:
  - `Submodule.ekr_vector_spaces`: Frankl–Wilson $s$-intersecting EKR theorem for $k$-subspaces.
  - `Submodule.natCard_le_max_qBinom_of_le_of_isSIntersecting`: relative-ambient EKR bound for
    $s$-intersecting families of $k$-subspaces contained in a fixed subspace $Y \le V$.
  - `Submodule.natCard_dimSlice_le_max_qBinom`: slice bound
    $|\mathcal{F}(k)| \le \max\bigl(\binom{n - k + \lfloor d/2 \rfloor}{\lfloor d/2 \rfloor}_q,
    \binom{k + \lfloor d/2 \rfloor}{\lfloor d/2 \rfloor}_q\bigr)$.
- **The $n = d + 1$ case of Theorem 1.2 (`\label{main_thm}`)**:
  - `Submodule.natCard_dimSlice_add_compl_le_qBinom`: complementary-layer matching bound
    $|\mathcal{F}(k)| + |\mathcal{F}(n - k)| \le \binom{n}{k}_q$ for $2k \le d = n - 1$.
  - `Submodule.card_le_of_finrank_eq_succ_even`: even-diameter case $n = 2t + 1$, $d = 2t$.
  - `Submodule.card_le_of_finrank_eq_succ_odd`: odd-diameter case $n = 2t + 2$, $d = 2t + 1$.

## Source correspondence

- `main.tex`:
  - Subsection 2.1, Lemma `\label{lem:equivform}` (lines 285–290):
    `Submodule.isCrossIntersecting_dimSlice_of_subspaceDiam_le`,
    `Submodule.isCrossIntersecting_dimSlice_of_subspaceDiam_eq`,
    `Submodule.isSIntersecting_dimSlice_of_subspaceDiam_le`,
    `Submodule.le_of_mem_dimSlice_of_subspaceDiam_le`.
  - Subsection 2.1, Theorem `\label{EKRVEC}` (lines 292–296):
    `Submodule.ekr_vector_spaces`,
    `Submodule.natCard_le_max_qBinom_of_le_of_isSIntersecting`.
  - Section 3, case $n = d + 1$ (lines 356–363):
    `Submodule.natCard_dimSlice_add_compl_le_qBinom`,
    `Submodule.card_le_of_finrank_eq_succ_even`,
    `Submodule.card_le_of_finrank_eq_succ_odd`.
  - Section 3, Eq. `\eqref{eq:slice}` (lines 365–368):
    `Submodule.natCard_dimSlice_le_max_qBinom`.

-/

@[expose] public section

namespace Papers.arxiv_2503_19239

namespace Submodule

open _root_.Submodule

/-! ### 1. Lemma 2.5 (`\label{lem:equivform}`): Diameter-to-Intersection Bridge -/

section DiameterToIntersection

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- If $\mathrm{diam}(\mathcal{F}) \le d$, then the dimension slices $\mathcal{F}(i)$ and
$\mathcal{F}(j)$ are cross-$((i + j - d + 1) / 2)$-intersecting in $V$. -/
theorem isCrossIntersecting_dimSlice_of_subspaceDiam_le {ℱ : Set (Submodule F V)} {d i j : ℕ}
    (hdiam : subspaceDiam ℱ ≤ d) :
    IsCrossIntersecting ((i + j - d + 1) / 2) (dimSlice ℱ i) (dimSlice ℱ j) := by
  intro A hA B hB
  have hdist : subspaceDist A B ≤ d := (subspaceDist_le_subspaceDiam hA.1 hB.1).trans hdiam
  have hgrass := subspaceDist_add_two_mul_inf A B
  rw [hA.2, hB.2] at hgrass
  omega

private lemma natCeil_sub_div_two_eq (a d : ℕ) :
    Nat.ceil (((a : ℝ) - (d : ℝ)) / 2) = (a - d + 1) / 2 := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    have hle : ((a : ℝ) - (d : ℝ)) ≤ (2 * ((a - d + 1) / 2) : ℕ) := by
      rcases le_or_gt a d with had | hda
      · have h0 : (a : ℝ) - (d : ℝ) ≤ 0 := by
          have : (a : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr had
          linarith
        exact h0.trans (Nat.cast_nonneg _)
      · have hnat : a - d ≤ 2 * ((a - d + 1) / 2) := by omega
        have hcast : ((a - d : ℕ) : ℝ) ≤ ((2 * ((a - d + 1) / 2) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        rwa [Nat.cast_sub hda.le] at hcast
    rw [Nat.cast_mul, Nat.cast_ofNat] at hle
    linarith
  · rcases le_or_gt a d with had | hda
    · have h0 : (a - d + 1) / 2 = 0 := by omega
      rw [h0]
      exact Nat.zero_le _
    · have hlt : (((a - d + 1) / 2 - 1 : ℕ) : ℝ) < ((a : ℝ) - (d : ℝ)) / 2 := by
        have hnat : 2 * ((a - d + 1) / 2 - 1) < a - d := by omega
        have hcast : ((2 * ((a - d + 1) / 2 - 1) : ℕ) : ℝ) < ((a - d : ℕ) : ℝ) :=
          Nat.cast_lt.mpr hnat
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hda.le] at hcast
        linarith
      have hceil_gt : (a - d + 1) / 2 - 1 < Nat.ceil (((a : ℝ) - (d : ℝ)) / 2) :=
        Nat.lt_ceil.mpr hlt
      omega

/-- If $\mathrm{diam}(\mathcal{F}) = d$, then the dimension slices $\mathcal{F}(i)$ and
$\mathcal{F}(j)$ are cross-$\lceil (i + j - d) / 2 \rceil$-intersecting in $V$. -/
theorem isCrossIntersecting_dimSlice_of_subspaceDiam_eq {ℱ : Set (Submodule F V)} {d i j : ℕ}
    (hdiam : subspaceDiam ℱ = d) :
    IsCrossIntersecting (Nat.ceil (((i : ℝ) + j - d) / 2)) (dimSlice ℱ i) (dimSlice ℱ j) := by
  have hceil : Nat.ceil (((i : ℝ) + j - d) / 2) = (i + j - d + 1) / 2 := by
    rw [← Nat.cast_add i j, natCeil_sub_div_two_eq (i + j) d]
  rw [hceil]
  exact isCrossIntersecting_dimSlice_of_subspaceDiam_le hdiam.le

/-- If $\mathrm{diam}(\mathcal{F}) \le d$, then every dimension slice $\mathcal{F}(k)$ is
$(k - \lfloor d / 2 \rfloor)$-intersecting in $V$. -/
theorem isSIntersecting_dimSlice_of_subspaceDiam_le {ℱ : Set (Submodule F V)} {d k : ℕ}
    (hdiam : subspaceDiam ℱ ≤ d) :
    IsSIntersecting (k - d / 2) (dimSlice ℱ k) := by
  have hcross := isCrossIntersecting_dimSlice_of_subspaceDiam_le (i := k) (j := k) hdiam
  intro A hA B hB
  have hle : k - d / 2 ≤ (k + k - d + 1) / 2 := by omega
  exact hle.trans (hcross A hA B hB)

/-- Forced inclusion between distant slices under a diameter bound: if
$\mathrm{diam}(\mathcal{F}) \le d$ and $i + d \le j + 1$, then every $X \in \mathcal{F}(i)$ is
contained in every $Y \in \mathcal{F}(j)$. -/
theorem le_of_mem_dimSlice_of_subspaceDiam_le {ℱ : Set (Submodule F V)} {d i j : ℕ}
    (hdiam : subspaceDiam ℱ ≤ d) (h : i + d ≤ j + 1) {X Y : Submodule F V}
    (hX : X ∈ dimSlice ℱ i) (hY : Y ∈ dimSlice ℱ j) : X ≤ Y := by
  have hcross := isCrossIntersecting_dimSlice_of_subspaceDiam_le (i := i) (j := j) hdiam X hX Y hY
  have hdim : Module.finrank F X ≤ Module.finrank F ↥(X ⊓ Y) := by
    rw [hX.2]
    omega
  have hinf : X ⊓ Y = X := Submodule.eq_of_le_of_finrank_le inf_le_left hdim
  exact hinf ▸ inf_le_right

end DiameterToIntersection

/-! ### 2. Vector-Space Erdős–Ko–Rado and Slice Inequality -/

section VectorSpaceEKR

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Frankl–Wilson $s$-intersecting Erdős–Ko–Rado theorem for $k$-dimensional subspaces of a
finite-dimensional vector space $V$ over a finite field $F$. -/
theorem ekr_vector_spaces {k s : ℕ} (hn : 2 * k - s ≤ Module.finrank F V)
    {ℱ : Set (Submodule F V)} (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k)
    (hInt : IsSIntersecting s ℱ) :
    Nat.card ℱ ≤
      max (qBinom (Nat.card F) (Module.finrank F V - s) (k - s))
        (qBinom (Nat.card F) (2 * k - s) (k - s)) :=
  natCard_le_max_qBinom_of_isSIntersecting hn hℱ hInt

/-- **Relative-ambient EKR bound**: if $\mathcal{F}$ is an $s$-intersecting family of
$k$-dimensional subspaces all contained in a fixed subspace $Y \le V$ with
$2k - s \le \dim_F Y$, then
$|\mathcal{F}| \le \max\bigl(\binom{\dim_F Y - s}{k - s}_q, \binom{2k - s}{k - s}_q\bigr)$. -/
theorem natCard_le_max_qBinom_of_le_of_isSIntersecting {Y : Submodule F V} {k s : ℕ}
    (hY : 2 * k - s ≤ Module.finrank F Y) {ℱ : Set (Submodule F V)}
    (hdim : ∀ A ∈ ℱ, Module.finrank F A = k) (hle : ∀ A ∈ ℱ, A ≤ Y)
    (hInt : IsSIntersecting s ℱ) :
    Nat.card ℱ ≤
      max (qBinom (Nat.card F) (Module.finrank F Y - s) (k - s))
        (qBinom (Nat.card F) (2 * k - s) (k - s)) := by
  let ℱ' : Set (Submodule F ↥Y) := (fun A : Submodule F V ↦ A.comap Y.subtype) '' ℱ
  have hcard : Nat.card ℱ = Nat.card ℱ' := by
    refine Nat.card_congr ?_
    refine Equiv.ofBijective
      (fun A : ↥ℱ ↦ (⟨A.1.comap Y.subtype, ⟨A.1, A.2, rfl⟩⟩ : ↥ℱ')) ⟨?_, ?_⟩
    · intro A B h
      have hcomap : A.1.comap Y.subtype = B.1.comap Y.subtype := congr_arg Subtype.val h
      have hmap := congr_arg (Submodule.map Y.subtype) hcomap
      rw [Submodule.map_comap_subtype, Submodule.map_comap_subtype,
        inf_eq_right.mpr (hle A.1 A.2), inf_eq_right.mpr (hle B.1 B.2)] at hmap
      exact Subtype.ext hmap
    · rintro ⟨B, ⟨A, hA, rfl⟩⟩
      exact ⟨⟨A, hA⟩, rfl⟩
  have hdim' : ∀ B ∈ ℱ', Module.finrank F B = k := by
    rintro _ ⟨A, hA, rfl⟩
    exact (Submodule.comapSubtypeEquivOfLe (hle A hA)).finrank_eq.trans (hdim A hA)
  have hInt' : IsSIntersecting s ℱ' := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    rw [← Submodule.comap_inf,
      (Submodule.comapSubtypeEquivOfLe (inf_le_left.trans (hle A hA))).finrank_eq]
    exact hInt A hA B hB
  rw [hcard]
  exact ekr_vector_spaces (F := F) (V := ↥Y) hY hdim' hInt'

/-- **Dimension-slice upper bound**: if $\mathrm{diam}(\mathcal{F}) \le d$ and
$t = \lfloor d / 2 \rfloor$ satisfies $t \le k$ and $k + t \le \dim_F V$, then
$|\mathcal{F}(k)| \le \max\bigl(\binom{\dim_F V - k + t}{t}_q, \binom{k + t}{t}_q\bigr)$. -/
theorem natCard_dimSlice_le_max_qBinom {ℱ : Set (Submodule F V)} {d k : ℕ}
    (hdiam : subspaceDiam ℱ ≤ d) (hk : d / 2 ≤ k) (hkn : k + d / 2 ≤ Module.finrank F V) :
    Nat.card (dimSlice ℱ k) ≤
      max (qBinom (Nat.card F) (Module.finrank F V - k + d / 2) (d / 2))
        (qBinom (Nat.card F) (k + d / 2) (d / 2)) := by
  have hInt : IsSIntersecting (k - d / 2) (dimSlice ℱ k) :=
    isSIntersecting_dimSlice_of_subspaceDiam_le hdiam
  have h2k : 2 * k - (k - d / 2) ≤ Module.finrank F V := by omega
  have hbound := ekr_vector_spaces (ℱ := dimSlice ℱ k) h2k (fun _ hA ↦ hA.2) hInt
  have h1 : Module.finrank F V - (k - d / 2) = Module.finrank F V - k + d / 2 := by omega
  have h2 : k - (k - d / 2) = d / 2 := by omega
  have h3 : 2 * k - (k - d / 2) = k + d / 2 := by omega
  rwa [h1, h2, h3] at hbound

end VectorSpaceEKR

/-! ### 3. The `n = d + 1` Case of the Isodiametric Inequality -/

section FinrankEqSucc

/-- **Complementary-layer matching bound**: over a finite division ring $F$, if
$\dim_F V = d + 1$, $\mathrm{diam}(\mathcal{F}) \le d$, and $2k \le d$, then
$|\mathcal{F}(k)| + |\mathcal{F}(\dim_F V - k)| \le \binom{\dim_F V}{k}_q$. -/
theorem natCard_dimSlice_add_compl_le_qBinom {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {ℱ : Set (Submodule F V)} {d k : ℕ}
    (hn : Module.finrank F V = d + 1) (hdiam : subspaceDiam ℱ ≤ d) (hk : 2 * k ≤ d) :
    Nat.card (dimSlice ℱ k) + Nat.card (dimSlice ℱ (Module.finrank F V - k)) ≤
      qBinom (Nat.card F) (Module.finrank F V) k := by
  have hFinV : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  let n : ℕ := Module.finrank F V
  let U : Set (Submodule F V) := {A | Module.finrank F A = k}
  let W : Set (Submodule F V) := {B | Module.finrank F B = n - k}
  have hne_k : k ≠ n - k := by omega
  let G : SimpleGraph (Submodule F V) :=
    { Adj := fun A B ↦
        (A ∈ U ∧ B ∈ W ∧ Disjoint A B) ∨ (A ∈ W ∧ B ∈ U ∧ Disjoint A B)
      symm := ⟨fun A B h ↦ by
        rcases h with ⟨hA, hB, hdisj⟩ | ⟨hA, hB, hdisj⟩
        · exact Or.inr ⟨hB, hA, hdisj.symm⟩
        · exact Or.inl ⟨hB, hA, hdisj.symm⟩⟩
      loopless := ⟨fun A h ↦ by
        rcases h with ⟨hAU, hAW, _⟩ | ⟨hAW, hAU, _⟩
        · exact hne_k (hAU.symm.trans hAW)
        · exact hne_k (hAU.symm.trans hAW)⟩ }
  let Vert := {X : Submodule F V // X ∈ U ∨ X ∈ W}
  let H : SimpleGraph Vert := G.induce (U ∪ W)
  let p₁ : Set Vert := {x | x.1 ∈ U}
  let p₂ : Set Vert := {x | x.1 ∈ W}
  have hbip : H.IsBipartiteWith p₁ p₂ := by
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_iff]
      rintro x ⟨hx1, hx2⟩
      exact hne_k (hx1.symm.trans hx2)
    · intro x y hxy
      rcases hxy with ⟨hxU, hyW, _⟩ | ⟨hxW, hyU, _⟩
      · exact Or.inl ⟨hxU, hyW⟩
      · exact Or.inr ⟨hxW, hyU⟩
  have hdeg_eq : ∀ (a b : ℕ), a + b = n → ∀ A : Submodule F V, Module.finrank F A = a →
      Nat.card {B : Submodule F V // Module.finrank F B = b ∧ Disjoint A B} =
        Nat.card F ^ (a * b) := by
    intro a b hab A hA
    have heq :
        Nat.card {B : Submodule F V // Module.finrank F B = b ∧ Disjoint A B} =
        Nat.card {B : Submodule F V //
          Module.finrank F B = b ∧ Module.finrank F ↥(A ⊓ B) = 0} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun B ↦ by
        rw [Submodule.finrank_eq_zero, disjoint_iff])
    rw [heq, natCard_finrank_eq_and_finrank_inf_eq_paper hA (Nat.zero_le b)]
    have hnb : Module.finrank F V - a = b := by omega
    simp [hnb]
  have hreg : H.IsRegularOfDegree (Nat.card F ^ (k * (n - k))) := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Fintype.card_coe (H.neighborFinset x),
      ← Nat.card_eq_fintype_card]
    rcases x.2 with hxU | hxW
    · have hcard_nb : Nat.card (H.neighborFinset x) =
          Nat.card {B : Submodule F V // Module.finrank F B = n - k ∧ Disjoint x.1 B} := by
        refine Nat.card_congr
          { toFun := fun y ↦ ⟨y.1.1, by
              have hadj := (SimpleGraph.mem_neighborFinset H x y.1).mp y.2
              rcases hadj with ⟨_, hyW, hdisj⟩ | ⟨hxW, _, _⟩
              · exact ⟨hyW, hdisj⟩
              · exact absurd (hxU.symm.trans hxW) hne_k⟩
            invFun := fun B ↦ ⟨⟨B.1, Or.inr B.2.1⟩,
              (SimpleGraph.mem_neighborFinset H x ⟨B.1, Or.inr B.2.1⟩).mpr
                (Or.inl ⟨hxU, B.2.1, B.2.2⟩)⟩
            left_inv := fun y ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun B ↦ Subtype.ext rfl }
      rw [hcard_nb, hdeg_eq k (n - k) (by omega) x.1 hxU]
    · have hcard_nb : Nat.card (H.neighborFinset x) =
          Nat.card {A : Submodule F V // Module.finrank F A = k ∧ Disjoint x.1 A} := by
        refine Nat.card_congr
          { toFun := fun y ↦ ⟨y.1.1, by
              have hadj := (SimpleGraph.mem_neighborFinset H x y.1).mp y.2
              rcases hadj with ⟨hxU, _, _⟩ | ⟨_, hyU, hdisj⟩
              · exact absurd (hxU.symm.trans hxW) hne_k
              · exact ⟨hyU, hdisj⟩⟩
            invFun := fun A ↦ ⟨⟨A.1, Or.inl A.2.1⟩,
              (SimpleGraph.mem_neighborFinset H x ⟨A.1, Or.inl A.2.1⟩).mpr
                (Or.inr ⟨hxW, A.2.1, A.2.2⟩)⟩
            left_inv := fun y ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun A ↦ Subtype.ext rfl }
      rw [hcard_nb, hdeg_eq (n - k) k (by omega) x.1 hxW, mul_comm]
  have hpos : 0 < Nat.card F ^ (k * (n - k)) := pow_pos Nat.card_pos _
  obtain ⟨f, hfbij, hfadj⟩ :=
    SimpleGraph.exists_bijective_adj_of_isBipartiteWith_of_isRegularOfDegree_pos hbip hreg hpos
  let S₁ : Finset ↥p₁ := Finset.univ.filter fun a : ↥p₁ ↦ a.1.1 ∈ ℱ
  let S₂ : Finset ↥p₁ := Finset.univ.filter fun a : ↥p₁ ↦ (f a).1.1 ∈ ℱ
  have hdisj_S : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    have hA_mem : a.1.1 ∈ ℱ := (Finset.mem_filter.mp ha₁).2
    have hB_mem : (f a).1.1 ∈ ℱ := (Finset.mem_filter.mp ha₂).2
    have hdisj_AB : Disjoint a.1.1 (f a).1.1 := by
      rcases hfadj a with ⟨_, _, hdisj⟩ | ⟨haW, _, _⟩
      · exact hdisj
      · exact absurd (a.2.symm.trans haW) hne_k
    have hinf0 : Module.finrank F ↥(a.1.1 ⊓ (f a).1.1) = 0 := by
      rw [disjoint_iff.mp hdisj_AB, finrank_bot]
    have hgrass := subspaceDist_add_two_mul_inf a.1.1 (f a).1.1
    have hdist_le : subspaceDist a.1.1 (f a).1.1 ≤ d :=
      (subspaceDist_le_subspaceDiam hA_mem hB_mem).trans hdiam
    have ha_dim : Module.finrank F a.1.1 = k := a.2
    have hfa_dim : Module.finrank F (f a).1.1 = n - k := (f a).2
    omega
  have hcard1 : Nat.card (dimSlice ℱ k) = S₁.card := by
    rw [← Fintype.card_coe S₁, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun A ↦ ⟨⟨⟨A.1, Or.inl A.2.2⟩, A.2.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2.1⟩⟩
        invFun := fun a ↦ ⟨a.1.1.1, (Finset.mem_filter.mp a.2).2, a.1.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext rfl)) }
  have hcard2 : Nat.card (dimSlice ℱ (n - k)) = S₂.card := by
    let e : ↥p₁ ≃ ↥p₂ := Equiv.ofBijective f hfbij
    rw [← Fintype.card_coe S₂, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun B ↦
          let y : ↥p₂ := ⟨⟨B.1, Or.inr B.2.2⟩, B.2.2⟩
          ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hy : f (e.symm y) = y := e.apply_symm_apply y
            rw [hy]
            exact B.2.1⟩⟩
        invFun := fun a ↦ ⟨(f a.1).1.1, (Finset.mem_filter.mp a.2).2, (f a.1).2⟩
        left_inv := fun B ↦ Subtype.ext (by
          dsimp only
          have hy : f (e.symm ⟨⟨B.1, Or.inr B.2.2⟩, B.2.2⟩) = ⟨⟨B.1, Or.inr B.2.2⟩, B.2.2⟩ :=
            e.apply_symm_apply _
          rw [hy])
        right_inv := fun a ↦ Subtype.ext (by
          dsimp only
          exact e.symm_apply_apply a.1) }
  have hcard_p1 : Fintype.card ↥p₁ = qBinom (Nat.card F) n k := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.natCard_finrank_eq (F := F) (V := V) k]
    exact Nat.card_congr
      { toFun := fun a ↦ ⟨a.1.1, a.2⟩
        invFun := fun A ↦ ⟨⟨A.1, Or.inl A.2⟩, A.2⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
  have hsum_le : S₁.card + S₂.card ≤ Fintype.card ↥p₁ := by
    rw [← Finset.card_union_of_disjoint hdisj_S]
    exact Finset.card_le_univ (S₁ ∪ S₂)
  rw [hcard1, hcard2]
  exact hsum_le.trans_eq hcard_p1

/-- Over a finite division ring $F$, if $\dim_F V = 2t + 1$ and $\mathrm{diam}(\mathcal{F}) \le 2t$,
then $|\mathcal{F}| \le \sum_{i = 0}^t \binom{\dim_F V}{i}_q$. -/
theorem card_le_of_finrank_eq_succ_even {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {t : ℕ} (hn : Module.finrank F V = 2 * t + 1)
    {ℱ : Set (Submodule F V)} (hdiam : subspaceDiam ℱ ≤ 2 * t) :
    Nat.card ℱ ≤ ∑ i ∈ Finset.range (t + 1), qBinom (Nat.card F) (Module.finrank F V) i := by
  rw [natCard_eq_sum_dimSlice]
  have hsplit :
      ∑ i ∈ Finset.range (Module.finrank F V + 1), Nat.card (dimSlice ℱ i) =
        ∑ i ∈ Finset.range (t + 1),
          (Nat.card (dimSlice ℱ i) + Nat.card (dimSlice ℱ (Module.finrank F V - i))) := by
    rw [Finset.sum_add_distrib, show Module.finrank F V + 1 = (t + 1) + (t + 1) by omega,
      Finset.sum_range_add]
    congr 1
    refine Finset.sum_nbij' (fun j ↦ t - j) (fun i ↦ t - i) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
    · intro i hi
      rw [Finset.mem_range] at hi ⊢
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      have hidx : t + 1 + j = Module.finrank F V - (t - j) := by omega
      rw [hidx]
  rw [hsplit]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact natCard_dimSlice_add_compl_le_qBinom hn hdiam (by omega)

/-- Over a finite field $F$, if $\dim_F V = 2t + 2$ and $\mathrm{diam}(\mathcal{F}) \le 2t + 1$,
then $|\mathcal{F}| \le \sum_{i = 0}^t \binom{\dim_F V}{i}_q + \binom{\dim_F V - 1}{t}_q$. -/
theorem card_le_of_finrank_eq_succ_odd {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {t : ℕ} (hn : Module.finrank F V = 2 * t + 2)
    {ℱ : Set (Submodule F V)} (hdiam : subspaceDiam ℱ ≤ 2 * t + 1) :
    Nat.card ℱ ≤
      (∑ i ∈ Finset.range (t + 1), qBinom (Nat.card F) (Module.finrank F V) i) +
        qBinom (Nat.card F) (Module.finrank F V - 1) t := by
  rw [natCard_eq_sum_dimSlice]
  have hsplit :
      ∑ i ∈ Finset.range (Module.finrank F V + 1), Nat.card (dimSlice ℱ i) =
        (∑ i ∈ Finset.range (t + 1),
          (Nat.card (dimSlice ℱ i) + Nat.card (dimSlice ℱ (Module.finrank F V - i)))) +
          Nat.card (dimSlice ℱ (t + 1)) := by
    rw [Finset.sum_add_distrib, show Module.finrank F V + 1 = ((t + 1) + 1) + (t + 1) by omega,
      Finset.sum_range_add, Finset.sum_range_succ]
    have hupper :
        ∑ j ∈ Finset.range (t + 1), Nat.card (dimSlice ℱ (t + 1 + 1 + j)) =
          ∑ i ∈ Finset.range (t + 1), Nat.card (dimSlice ℱ (Module.finrank F V - i)) := by
      refine Finset.sum_nbij' (fun j ↦ t - j) (fun i ↦ t - i) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj ⊢
        omega
      · intro i hi
        rw [Finset.mem_range] at hi ⊢
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        have hidx : t + 1 + 1 + j = Module.finrank F V - (t - j) := by omega
        rw [hidx]
    rw [hupper]
    omega
  rw [hsplit]
  have hpairs :
      ∑ i ∈ Finset.range (t + 1),
        (Nat.card (dimSlice ℱ i) + Nat.card (dimSlice ℱ (Module.finrank F V - i))) ≤
        ∑ i ∈ Finset.range (t + 1), qBinom (Nat.card F) (Module.finrank F V) i := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact natCard_dimSlice_add_compl_le_qBinom hn hdiam (by omega)
  have hmid :
      Nat.card (dimSlice ℱ (t + 1)) ≤ qBinom (Nat.card F) (Module.finrank F V - 1) t := by
    have hInt : IsSIntersecting 1 (dimSlice ℱ (t + 1)) := by
      have h := isSIntersecting_dimSlice_of_subspaceDiam_le (k := t + 1) hdiam
      rwa [show t + 1 - (2 * t + 1) / 2 = 1 by omega] at h
    have hbound := ekr_vector_spaces (ℱ := dimSlice ℱ (t + 1)) (k := t + 1) (s := 1) (by omega)
      (fun _ hA ↦ hA.2) hInt
    have hmax :
        max (qBinom (Nat.card F) (Module.finrank F V - 1) (t + 1 - 1))
          (qBinom (Nat.card F) (2 * (t + 1) - 1) (t + 1 - 1)) =
        qBinom (Nat.card F) (Module.finrank F V - 1) t := by
      rw [show Module.finrank F V - 1 = 2 * t + 1 by omega,
        show 2 * (t + 1) - 1 = 2 * t + 1 by omega, show t + 1 - 1 = t by omega, max_self]
    rwa [hmax] at hbound
  exact Nat.add_le_add hpairs hmid

end FinrankEqSucc

end Submodule

end Papers.arxiv_2503_19239

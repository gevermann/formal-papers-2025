module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Caravelli and Jean-Charles Delvenne, "Analog and Symbolic Computation through the
Koopman Framework", arXiv:2510.05863 (v1), https://arxiv.org/abs/2510.05863, J. Phys. Complex.
7 025012 (2026). Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Computability.DFA
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2510_05863.KoopmanBasics

/-!
# Coarse-Grained Driven Automata, Halting Basins, and Koopman Eigenvalue-1 Multiplicity

This module formalizes Section 5 of Caravelli–Delvenne (`arXiv:2510.05863v1`):

1. **Coarse-grained driven dynamical systems and automata**: a partition `Ω : Q → Set X` of a
   state space $X$ (`IsCoarsePartition`), an input-space coarse-graining `Θ : U → Alph`
   ($U_\sigma = \Theta^{-1}(\{\sigma\})$), coarse-grained characteristic observables
   $\chi_q : X \to \mathbb{C}$, the autonomous and driven Koopman actions
   $(\mathcal{K} g)(x) = g(F(x))$ and $(\mathcal{K} g)(x, u) = g(F(x, u))$, driven absorbing
   regions (`IsDrivenAbsorbing`), and the induced deterministic finite automaton `DFA`
   correspondence (`RealizesDFA`).
2. **Absorbing (halting) regions and basins of attraction (Theorem 3)**:
   - An absorbing set $H \subseteq X$ under $F : X \to X$ satisfies $F(H) \subseteq H$, so
     $(\mathcal{K} \chi_H)(x) = \chi_H(x) = 1$ when restricted to $x \in H$
     (`IsAbsorbing.stateKoopman_setIndicator_eq_of_mem`, and analogously in the driven setting via
     `IsDrivenAbsorbing.drivenKoopman_setIndicator_eq_one_of_mem`).
   - Its basin of attraction
     $B(H) = \{ x \in X \mid \exists n \in \mathbb{N},\; F^{[n]}(x) \in H \}$
     satisfies exact preimage invariance $F^{-1}(B(H)) = B(H)$ (`IsAbsorbing.preimage_basin_eq`).
   - Consequently, the Koopman operator fixes $\chi_{B(H)}$ globally across $X$—both on
     all observables (`IsAbsorbing.stateKoopman_basinIndicator`) and on $C(X, \mathbb{C})$ via
     `koopmanCLM` when $B(H)$ is clopen (`IsAbsorbing.koopmanCLM_clopenIndicator_basin`).
   - Counterexamples on both finite discrete space (`exists_absorbing_indicator_not_eigenfunction`)
     and compact Cantor space $\mathbb{N} \to \mathrm{Bool}$
     (`exists_cantor_absorbing_clopenIndicator_not_eigenfunction`) show that $\chi_H$ itself fails
     global invariance $\mathcal{K} \chi_H = \chi_H$ whenever $F^{-1}(H) \supsetneq H$, whereas
     $\chi_{B(H)}$ is globally invariant.
3. **Multiplicity of eigenvalue $1$ (Corollary 1) and Section 5 examples**:
   - Pairwise disjoint nonempty absorbing regions $\{H_i\}_{i \in I}$ have pairwise disjoint
     basins (`pairwise_disjoint_basin`), yielding linearly independent eigenvalue-$1$
     eigenfunctions and lower-bounding $\dim_{\mathbb{C}} \ker(\mathcal{K} - I)$ by $|I|$ both on
     all observables (`card_le_rank_koopmanEigenspace_one`, `card_le_finrank_koopmanEigenspace_one`)
     and on continuous observables $C(X, \mathbb{C})$ (`card_le_rank_koopmanCLM_eigenspace_one`).
   - All three concrete examples from Section 5: the non-absorbing two-state automaton
     (`twoStateAutomatonDFA`, steps $a$ and $b$), the absorbing two-state automaton
     (`absorbingTwoStateDFA`), and transient-to-halting weight transfer
     (`transientToHalting_weight_transfer`).

## Main declarations

- `Papers.arxiv_2510_05863.IsCoarsePartition`, `Papers.arxiv_2510_05863.setIndicator`,
  `Papers.arxiv_2510_05863.stateKoopman`, `Papers.arxiv_2510_05863.drivenKoopman`,
  `Papers.arxiv_2510_05863.IsDrivenAbsorbing`, `Papers.arxiv_2510_05863.RealizesDFA`:
  coarse-grained driven automata and Koopman actions.
- `Papers.arxiv_2510_05863.IsAbsorbing`, `Papers.arxiv_2510_05863.basin`,
  `Papers.arxiv_2510_05863.IsAbsorbing.stateKoopman_setIndicator_eq_of_mem`,
  `Papers.arxiv_2510_05863.IsAbsorbing.preimage_basin_eq`,
  `Papers.arxiv_2510_05863.IsAbsorbing.stateKoopman_basinIndicator`,
  `Papers.arxiv_2510_05863.IsAbsorbing.koopmanCLM_clopenIndicator_basin`:
  absorbing sets, basins of attraction, restricted invariance on $H$, and Theorem 3.
- `Papers.arxiv_2510_05863.pairwise_disjoint_basin`,
  `Papers.arxiv_2510_05863.card_le_rank_koopmanEigenspace_one`,
  `Papers.arxiv_2510_05863.card_le_finrank_koopmanEigenspace_one`,
  `Papers.arxiv_2510_05863.card_le_rank_koopmanCLM_eigenspace_one`,
  `Papers.arxiv_2510_05863.one_le_rank_koopmanEigenspace_one`:
  Corollary 1 (eigenvalue-$1$ multiplicity lower bounds).
- `Papers.arxiv_2510_05863.exists_absorbing_indicator_not_eigenfunction`,
  `Papers.arxiv_2510_05863.exists_cantor_absorbing_clopenIndicator_not_eigenfunction`,
  `Papers.arxiv_2510_05863.twoStateAutomatonDFA`,
  `Papers.arxiv_2510_05863.absorbingTwoStateDFA`,
  `Papers.arxiv_2510_05863.transientToHalting_weight_transfer`,
  `Papers.arxiv_2510_05863.twoHaltingStates_finrank_ge_two`:
  counterexamples and concrete examples.

## Source correspondence

- `main2.tex` (`arXiv:2510.05863v1`), Section 5 (Subsections
  5.1–5.4, Definition of Halting state, Theorem 3, Corollary 1, and all three Section 5 examples).

## Formalization Notes

See `README.md#formalization-notes` for the Definition of Halting state (Section 5.2):
$\mathcal{K}\chi_{\Omega_h} = \chi_{\Omega_h}$ fails globally on $X$ whenever
$F^{-1}(\Omega_h) \supsetneq \Omega_h$; rather, $\chi_{\Omega_h}$ is invariant when restricted to
$\Omega_h$ (as stated in Subsection 5.4), while the basin indicator $\chi_{B(\Omega_h)}$ is
globally invariant across $X$ (Theorem 3).
-/

@[expose] public section

namespace Papers.arxiv_2510_05863

open Set Function
open scoped Topology BigOperators

/-! ### 1. Coarse-grained partitions and Koopman linear operators on observable spaces -/

section CoarseGraining

variable {X Q U Alph : Type*}

/-- A family of subsets `Ω : Q → Set X` is a coarse-grained partition of `X` if its regions are
pairwise disjoint and cover `X`. -/
def IsCoarsePartition (Ω : Q → Set X) : Prop :=
  Pairwise (fun q q' ↦ Disjoint (Ω q) (Ω q')) ∧ ⋃ q, Ω q = Set.univ

/-- Definitional equality for `IsCoarsePartition`. -/
theorem isCoarsePartition_def (Ω : Q → Set X) :
    IsCoarsePartition Ω =
      (Pairwise (fun q q' ↦ Disjoint (Ω q) (Ω q')) ∧ ⋃ q, Ω q = Set.univ) := rfl

/-- Unfolded characterization of `IsCoarsePartition`. -/
@[simp, grind =]
theorem isCoarsePartition_iff {Ω : Q → Set X} :
    IsCoarsePartition Ω ↔
      Pairwise (fun q q' ↦ Disjoint (Ω q) (Ω q')) ∧ ⋃ q, Ω q = Set.univ := Iff.rfl

/-- Characteristic observable $\chi_S : X \to \mathbb{C}$ of a subset $S \subseteq X$. -/
noncomputable def setIndicator (S : Set X) : X → ℂ := by
  classical exact S.indicator (fun _ ↦ (1 : ℂ))

/-- Definitional equality for `setIndicator`. -/
theorem setIndicator_def (S : Set X) :
    setIndicator S = by classical exact S.indicator (fun _ ↦ (1 : ℂ)) := rfl

/-- Evaluation of `setIndicator S` at a point in `S`. -/
@[simp, grind =]
theorem setIndicator_of_mem {S : Set X} {x : X} (hx : x ∈ S) :
    setIndicator S x = 1 := by
  classical simp [setIndicator_def, hx]

/-- Evaluation of `setIndicator S` at a point outside `S`. -/
@[simp, grind =]
theorem setIndicator_of_notMem {S : Set X} {x : X} (hx : x ∉ S) :
    setIndicator S x = 0 := by
  classical simp [setIndicator_def, hx]

/-- `setIndicator S` is nonzero if and only if `S` is nonempty. -/
theorem setIndicator_ne_zero_iff {S : Set X} : setIndicator S ≠ 0 ↔ S.Nonempty := by
  constructor
  · intro hne
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply hne
    ext x
    simp [hempty]
  · rintro ⟨x, hx⟩ hzero
    have := congrFun hzero x
    simp [hx] at this

/-- Pointwise agreement between `clopenIndicator` and `setIndicator`. -/
@[simp, grind =]
theorem clopenIndicator_eq_setIndicator [TopologicalSpace X] {A : Set X} (hA : IsClopen A)
    (x : X) :
    clopenIndicator hA x = setIndicator A x := by
  by_cases hx : x ∈ A <;> simp [hx]

/-- A clopen indicator in $C(X, \mathbb{C})$ is nonzero if and only if the underlying set is
nonempty. -/
theorem clopenIndicator_ne_zero_iff [TopologicalSpace X] {A : Set X} (hA : IsClopen A) :
    clopenIndicator hA ≠ 0 ↔ A.Nonempty := by
  constructor
  · intro hne
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply hne
    ext x
    have hx : x ∉ A := by simp [hempty]
    simp [hx]
  · rintro ⟨x, hx⟩ hzero
    have hev := congrArg (fun f : C(X, ℂ) ↦ f x) hzero
    simp [hx] at hev

/-- The Koopman linear operator $\mathcal{K}_F : (X \to \mathbb{C}) \to_{\mathbb{C}}
(X \to \mathbb{C})$ associated with a discrete-time autonomous evolution law $F : X \to X$. -/
def stateKoopman (F : X → X) : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun g := g ∘ F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional equality for `stateKoopman`. -/
theorem stateKoopman_def (F : X → X) (g : X → ℂ) : stateKoopman F g = g ∘ F := rfl

/-- Pointwise evaluation of `stateKoopman F`. -/
@[simp, grind =]
theorem stateKoopman_apply (F : X → X) (g : X → ℂ) (x : X) :
    stateKoopman F g x = g (F x) := rfl

/-- Pointwise evaluation of iterates of `stateKoopman F`:
$((\mathcal{K}_F)^n g)(x) = g(F^{[n]}(x))$. -/
@[simp, grind =]
theorem stateKoopman_pow_apply (F : X → X) (n : ℕ) (g : X → ℂ) (x : X) :
    ((stateKoopman F) ^ n) g x = g (F^[n] x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, stateKoopman_apply, ih, Function.iterate_succ_apply]

/-- The constant observable `fun _ ↦ (1 : ℂ)` is fixed by `stateKoopman F`. -/
@[simp, grind =]
theorem stateKoopman_const_one (F : X → X) :
    stateKoopman F (fun _ ↦ (1 : ℂ)) = fun _ ↦ (1 : ℂ) := rfl

/-- The driven Koopman action on state observables $g : X \to \mathbb{C}$ under an input-driven
evolution $F : X \to U \to X$, returning $(x, u) \mapsto g(F(x, u))$. -/
def drivenKoopman (F : X → U → X) : (X → ℂ) →ₗ[ℂ] (X × U → ℂ) where
  toFun g xu := g (F xu.1 xu.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional equality for `drivenKoopman`. -/
theorem drivenKoopman_def (F : X → U → X) (g : X → ℂ) :
    drivenKoopman F g = fun xu ↦ g (F xu.1 xu.2) := rfl

/-- Pointwise evaluation of `drivenKoopman F`. -/
@[simp, grind =]
theorem drivenKoopman_apply (F : X → U → X) (g : X → ℂ) (x : X) (u : U) :
    drivenKoopman F g (x, u) = g (F x u) := rfl

/-- A subset $H \subseteq X$ is absorbing under a driven evolution $F : X \to U \to X$ if
$F(H, u) \subseteq H$ for every input $u \in U$. -/
def IsDrivenAbsorbing (F : X → U → X) (H : Set X) : Prop :=
  ∀ u : U, Set.MapsTo (fun x ↦ F x u) H H

/-- Definitional equality for `IsDrivenAbsorbing`. -/
theorem isDrivenAbsorbing_def (F : X → U → X) (H : Set X) :
    IsDrivenAbsorbing F H = ∀ u : U, Set.MapsTo (fun x ↦ F x u) H H := rfl

/-- Unfolded characterization of `IsDrivenAbsorbing`. -/
@[simp, grind =]
theorem isDrivenAbsorbing_iff {F : X → U → X} {H : Set X} :
    IsDrivenAbsorbing F H ↔ ∀ (u : U) ⦃x : X⦄, x ∈ H → F x u ∈ H := Iff.rfl

/-- Restricted invariance of $\chi_H$ under `drivenKoopman F` when $H$ is driven-absorbing: for
every $x \in H$ and $u \in U$, $(\mathcal{K} \chi_H)(x, u) = \chi_H(x)$. -/
theorem IsDrivenAbsorbing.drivenKoopman_setIndicator_eq_of_mem {F : X → U → X} {H : Set X}
    (hH : IsDrivenAbsorbing F H) {x : X} (hx : x ∈ H) (u : U) :
    drivenKoopman F (setIndicator H) (x, u) = setIndicator H x := by
  rw [drivenKoopman_apply, setIndicator_of_mem (hH u hx), setIndicator_of_mem hx]

/-- On a driven-absorbing region $H$, the driven Koopman action on $\chi_H$ evaluates to $1$ for
every $x \in H$ and $u \in U$. -/
theorem IsDrivenAbsorbing.drivenKoopman_setIndicator_eq_one_of_mem {F : X → U → X} {H : Set X}
    (hH : IsDrivenAbsorbing F H) {x : X} (hx : x ∈ H) (u : U) :
    drivenKoopman F (setIndicator H) (x, u) = 1 := by
  rw [hH.drivenKoopman_setIndicator_eq_of_mem hx u, setIndicator_of_mem hx]

/-- A coarse-grained driven system $(F, \Omega, \Theta)$ realizes a deterministic finite automaton
`M : DFA Alph Q` if $\Omega$ partitions $X$ and for every state $q \in Q$ and input symbol
$\sigma \in \mathrm{Alph}$, $F(\Omega_q, \Theta^{-1}(\{\sigma\})) \subseteq
\Omega_{M.\mathrm{step}\,q\,\sigma}$. -/
def RealizesDFA (F : X → U → X) (Ω : Q → Set X) (Θ : U → Alph) (M : DFA Alph Q) : Prop :=
  IsCoarsePartition Ω ∧
    ∀ (q : Q) (σ : Alph) ⦃x : X⦄ ⦃u : U⦄, x ∈ Ω q → Θ u = σ → F x u ∈ Ω (M.step q σ)

/-- Definitional equality for `RealizesDFA`. -/
theorem realizesDFA_def (F : X → U → X) (Ω : Q → Set X) (Θ : U → Alph) (M : DFA Alph Q) :
    RealizesDFA F Ω Θ M =
      (IsCoarsePartition Ω ∧
        ∀ (q : Q) (σ : Alph) ⦃x : X⦄ ⦃u : U⦄, x ∈ Ω q → Θ u = σ → F x u ∈ Ω (M.step q σ)) := rfl

/-- Unfolded characterization of `RealizesDFA`. -/
@[simp, grind =]
theorem realizesDFA_iff {F : X → U → X} {Ω : Q → Set X} {Θ : U → Alph} {M : DFA Alph Q} :
    RealizesDFA F Ω Θ M ↔
      IsCoarsePartition Ω ∧
        ∀ (q : Q) (σ : Alph) ⦃x : X⦄ ⦃u : U⦄, x ∈ Ω q → Θ u = σ → F x u ∈ Ω (M.step q σ) :=
  Iff.rfl

/-- When $(F, \Omega, \Theta)$ realizes `M : DFA Alph Q`, the driven Koopman action on
characteristic observables $\chi_{q'}$ evaluates to $1$ on $\Omega_q \times \Theta^{-1}(\{\sigma\})$
if and only if $q' = M.\mathrm{step}\,q\,\sigma$, and $0$ otherwise. -/
theorem drivenKoopman_setIndicator_of_realizesDFA {F : X → U → X} {Ω : Q → Set X} {Θ : U → Alph}
    {M : DFA Alph Q} (hR : RealizesDFA F Ω Θ M) {q q' : Q} {σ : Alph} {x : X} {u : U}
    (hx : x ∈ Ω q) (hu : Θ u = σ) :
    drivenKoopman F (setIndicator (Ω q')) (x, u) =
      by classical exact if q' = M.step q σ then 1 else 0 := by
  classical
  have hmem : F x u ∈ Ω (M.step q σ) := hR.2 q σ hx hu
  rw [drivenKoopman_apply]
  by_cases hq : q' = M.step q σ
  · subst hq; simp [hmem]
  · have hnot : F x u ∉ Ω q' := (hR.1.1 hq).notMem_of_mem_right hmem
    simp [hq, hnot]

end CoarseGraining

/-! ### 2. Absorbing (halting) sets, basins of attraction, and Koopman invariance -/

section AbsorbingAndBasins

variable {X : Type*}

/-- A subset $H \subseteq X$ is absorbing (a halting region) under $F : X \to X$ if
$F(H) \subseteq H$. -/
def IsAbsorbing (F : X → X) (H : Set X) : Prop :=
  Set.MapsTo F H H

/-- Definitional equality for `IsAbsorbing`. -/
theorem isAbsorbing_def (F : X → X) (H : Set X) : IsAbsorbing F H = Set.MapsTo F H H := rfl

/-- Unfolded characterization of `IsAbsorbing`. -/
@[simp, grind =]
theorem isAbsorbing_iff {F : X → X} {H : Set X} :
    IsAbsorbing F H ↔ ∀ ⦃x : X⦄, x ∈ H → F x ∈ H := Iff.rfl

/-- If $H$ is absorbing under $F$, then all forward iterates $F^{[n]}$ map $H$ into $H$. -/
theorem IsAbsorbing.iterate {F : X → X} {H : Set X} (hH : IsAbsorbing F H) (n : ℕ) :
    Set.MapsTo (F^[n]) H H :=
  Set.MapsTo.iterate hH n

/-- Restricted invariance of $\chi_H$ on an absorbing set $H$: for every $x \in H$,
$(\mathcal{K} \chi_H)(x) = \chi_H(x)$. -/
theorem IsAbsorbing.stateKoopman_setIndicator_eq_of_mem {F : X → X} {H : Set X}
    (hH : IsAbsorbing F H) {x : X} (hx : x ∈ H) :
    stateKoopman F (setIndicator H) x = setIndicator H x := by
  rw [stateKoopman_apply, setIndicator_of_mem (hH hx), setIndicator_of_mem hx]

/-- On an absorbing set $H$, $(\mathcal{K} \chi_H)(x) = 1$ for every $x \in H$. -/
theorem IsAbsorbing.stateKoopman_setIndicator_eq_one_of_mem {F : X → X} {H : Set X}
    (hH : IsAbsorbing F H) {x : X} (hx : x ∈ H) :
    stateKoopman F (setIndicator H) x = 1 := by
  rw [hH.stateKoopman_setIndicator_eq_of_mem hx, setIndicator_of_mem hx]

/-- The basin of attraction of $H \subseteq X$ under $F : X \to X$:
$B(H) = \{ x \in X \mid \exists n \in \mathbb{N},\; F^{[n]}(x) \in H \}$. -/
def basin (F : X → X) (H : Set X) : Set X :=
  {x : X | ∃ n : ℕ, F^[n] x ∈ H}

/-- Definitional equality for `basin`. -/
theorem basin_def (F : X → X) (H : Set X) : basin F H = {x : X | ∃ n : ℕ, F^[n] x ∈ H} := rfl

/-- Membership characterization for `basin F H`. -/
@[simp, grind =]
theorem mem_basin_iff {F : X → X} {H : Set X} {x : X} :
    x ∈ basin F H ↔ ∃ n : ℕ, F^[n] x ∈ H := Iff.rfl

/-- Every set $H$ is contained in its own basin $B(H)$ (via $n = 0$). -/
theorem subset_basin (F : X → X) (H : Set X) : H ⊆ basin F H :=
  fun _ hx ↦ ⟨0, hx⟩

/-- If $H$ is nonempty, then its basin $B(H)$ is nonempty. -/
theorem basin_nonempty {F : X → X} {H : Set X} (hne : H.Nonempty) : (basin F H).Nonempty :=
  hne.mono (subset_basin F H)

/-- For an absorbing set $H$, once an orbit enters $H$ at time $n$, it stays in $H$ for all
$m \ge n$. -/
theorem IsAbsorbing.iterate_mem_of_le {F : X → X} {H : Set X} (hH : IsAbsorbing F H)
    {x : X} {n m : ℕ} (hn : F^[n] x ∈ H) (hnm : n ≤ m) : F^[m] x ∈ H := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [add_comm, Function.iterate_add_apply]
  exact hH.iterate k hn

/-- For an absorbing set $H$, the basin $B(H)$ is completely invariant under $F$:
$F(x) \in B(H) \iff x \in B(H)$. -/
theorem IsAbsorbing.mem_basin_iff_apply_mem_basin {F : X → X} {H : Set X} (hH : IsAbsorbing F H)
    (x : X) : F x ∈ basin F H ↔ x ∈ basin F H := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩
  · rintro ⟨n, hn⟩
    cases n with
    | zero =>
      exact ⟨0, hH hn⟩
    | succ k =>
      exact ⟨k, by rwa [Function.iterate_succ_apply] at hn⟩

/-- Preimage invariance of the basin of an absorbing set: $F^{-1}(B(H)) = B(H)$. -/
theorem IsAbsorbing.preimage_basin_eq {F : X → X} {H : Set X} (hH : IsAbsorbing F H) :
    F ⁻¹' basin F H = basin F H :=
  Set.ext hH.mem_basin_iff_apply_mem_basin

/-- For any absorbing set $H \subseteq X$ under $F : X \to X$, the characteristic observable
$\chi_{B(H)}$ of its basin of attraction satisfies $\mathcal{K} \chi_{B(H)} = \chi_{B(H)}$
everywhere on $X$. -/
theorem IsAbsorbing.stateKoopman_basinIndicator {F : X → X} {H : Set X} (hH : IsAbsorbing F H) :
    stateKoopman F (setIndicator (basin F H)) = setIndicator (basin F H) := by
  ext x
  rw [stateKoopman_apply]
  by_cases hx : x ∈ basin F H
  · have hFx : F x ∈ basin F H := (hH.mem_basin_iff_apply_mem_basin x).mpr hx
    rw [setIndicator_of_mem hx, setIndicator_of_mem hFx]
  · have hFx : F x ∉ basin F H := fun h ↦ hx ((hH.mem_basin_iff_apply_mem_basin x).mp h)
    rw [setIndicator_of_notMem hx, setIndicator_of_notMem hFx]

/-- For an absorbing set $H$, the basin indicator $\chi_{B(H)}$ lies in the eigenvalue-$1$
eigenspace $\ker(\mathcal{K} - I)$ of `stateKoopman F`. -/
theorem IsAbsorbing.basinIndicator_mem_eigenspace_one {F : X → X} {H : Set X}
    (hH : IsAbsorbing F H) :
    setIndicator (basin F H) ∈ Module.End.eigenspace (stateKoopman F) (1 : ℂ) := by
  rw [Module.End.mem_eigenspace_iff, one_smul]
  exact hH.stateKoopman_basinIndicator

/-- When $H$ is nonempty and absorbing, $\chi_{B(H)}$ witnesses that $1$ is an eigenvalue of
`stateKoopman F`. -/
theorem IsAbsorbing.hasEigenvalue_one {F : X → X} {H : Set X} (hH : IsAbsorbing F H)
    (hne : H.Nonempty) :
    Module.End.HasEigenvalue (stateKoopman F) (1 : ℂ) := by
  rw [Module.End.hasEigenvalue_iff]
  intro hbot
  have hmem := hH.basinIndicator_mem_eigenspace_one
  rw [hbot, Submodule.mem_bot] at hmem
  exact (setIndicator_ne_zero_iff.mpr (basin_nonempty hne)) hmem

/-- Discrete counterexample showing why the basin $B(H)$ (rather than $H$ itself) is required for
global eigenvalue-$1$ invariance: on `Bool` under the constant map $F(\cdot) = \mathrm{true}$,
$H = \{\mathrm{true}\}$ is absorbing and nonempty, yet $\mathcal{K} \chi_H \neq \chi_H$ globally
while $\mathcal{K} \chi_{B(H)} = \chi_{B(H)}$ holds everywhere. -/
theorem exists_absorbing_indicator_not_eigenfunction :
    ∃ (F : Bool → Bool) (H : Set Bool),
      IsAbsorbing F H ∧ H.Nonempty ∧
      stateKoopman F (setIndicator H) ≠ setIndicator H ∧
      stateKoopman F (setIndicator (basin F H)) = setIndicator (basin F H) := by
  refine ⟨fun _ ↦ true, {true}, ?_, ⟨true, rfl⟩, ?_, ?_⟩
  · intro _ _; rfl
  · intro heq
    have h := congrFun heq false
    simp [stateKoopman_apply] at h
  · exact IsAbsorbing.stateKoopman_basinIndicator (fun _ _ ↦ rfl)

/-- On compact Cantor space $\mathbb{N} \to \mathrm{Bool}$, there exist a continuous map
$F : C(\mathbb{N} \to \mathrm{Bool}, \mathbb{N} \to \mathrm{Bool})$ and a coarse-grained partition
into two nonempty clopen cylinders $\Omega_{\mathrm{true}}, \Omega_{\mathrm{false}}$ such that
$H = \Omega_{\mathrm{true}}$ is absorbing under $F$, yet the continuous indicator $\chi_H$ fails
$\mathcal{K} \chi_H = \chi_H$ in $C(\mathbb{N} \to \mathrm{Bool}, \mathbb{C})$ while the clopen
basin indicator $\chi_{B(H)}$ satisfies $\mathcal{K} \chi_{B(H)} = \chi_{B(H)}$. -/
theorem exists_cantor_absorbing_clopenIndicator_not_eigenfunction :
    ∃ (F : C(ℕ → Bool, ℕ → Bool)) (Ω : Bool → Set (ℕ → Bool))
      (hH : IsClopen (Ω true)) (hBasin : IsClopen (basin F (Ω true))),
      IsCoarsePartition Ω ∧
      (∀ b : Bool, IsClopen (Ω b) ∧ (Ω b).Nonempty) ∧
      IsAbsorbing F (Ω true) ∧
      koopmanCLM F (clopenIndicator hH) ≠ clopenIndicator hH ∧
      koopmanCLM F (clopenIndicator hBasin) = clopenIndicator hBasin := by
  let Ω : Bool → Set (ℕ → Bool) := fun b ↦ PiNat.wordCylinder [b]
  let F : C(ℕ → Bool, ℕ → Bool) :=
    { toFun := fun x n ↦ if n = 0 then true else x n
      continuous_toFun := continuous_pi fun n ↦ by
        by_cases hn : n = 0
        · subst hn; simp only [↓reduceIte]; exact continuous_const
        · simp only [hn, ↓reduceIte]; exact continuous_apply n }
  have hmem_cyl : ∀ (b : Bool) (x : ℕ → Bool), x ∈ Ω b ↔ x 0 = b := fun b x ↦ by
    rw [PiNat.mem_wordCylinder_iff]
    constructor
    · intro h; simpa using h 0 (by simp)
    · intro h0 i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simpa using h0
  have habs : IsAbsorbing F (Ω true) := fun x _ ↦ by
    rw [hmem_cyl]
    rfl
  have hBasin_eq : basin F (Ω true) = Set.univ := by
    ext x
    simp only [mem_basin_iff, Set.mem_univ, iff_true]
    refine ⟨1, ?_⟩
    rw [Function.iterate_one, hmem_cyl]
    rfl
  have hH : IsClopen (Ω true) := PiNat.isClopen_wordCylinder [true]
  have hBasin : IsClopen (basin F (Ω true)) := hBasin_eq ▸ isClopen_univ
  refine ⟨F, Ω, hH, hBasin, ?_, ?_, habs, ?_, ?_⟩
  · refine ⟨fun b₁ b₂ hb ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hb ?_, ?_⟩
    · rw [← (hmem_cyl b₁ x).mp hx₁, (hmem_cyl b₂ x).mp hx₂]
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨x 0, (hmem_cyl (x 0) x).mpr rfl⟩
  · intro b
    exact ⟨PiNat.isClopen_wordCylinder [b], PiNat.wordCylinder_nonempty [b]⟩
  · intro heq
    have hev := congrArg (fun g : C(ℕ → Bool, ℂ) ↦ g (fun _ ↦ false)) heq
    have hF_mem : F (fun _ ↦ false) ∈ Ω true := by rw [hmem_cyl]; rfl
    have h0_notMem : (fun _ : ℕ ↦ false) ∉ Ω true := by simp [hmem_cyl]
    rw [koopmanCLM_apply, clopenIndicator_of_mem hH hF_mem,
      clopenIndicator_of_notMem hH h0_notMem] at hev
    exact one_ne_zero hev
  · ext x
    have hxB : x ∈ basin F (Ω true) := hBasin_eq ▸ Set.mem_univ x
    have hFxB : F x ∈ basin F (Ω true) := hBasin_eq ▸ Set.mem_univ (F x)
    rw [koopmanCLM_apply, clopenIndicator_of_mem hBasin hFxB, clopenIndicator_of_mem hBasin hxB]

/-! ### 3. Disjoint basins, continuous Koopman invariance, and eigenvalue-1 multiplicity -/

/-- Disjoint absorbing sets have disjoint basins of attraction. -/
theorem disjoint_basin_of_isAbsorbing {F : X → X} {H₁ H₂ : Set X}
    (hH₁ : IsAbsorbing F H₁) (hH₂ : IsAbsorbing F H₂) (hdisj : Disjoint H₁ H₂) :
    Disjoint (basin F H₁) (basin F H₂) := by
  rw [Set.disjoint_left]
  rintro x ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
  have h1 : F^[max n₁ n₂] x ∈ H₁ := hH₁.iterate_mem_of_le hn₁ (le_max_left n₁ n₂)
  have h2 : F^[max n₁ n₂] x ∈ H₂ := hH₂.iterate_mem_of_le hn₂ (le_max_right n₁ n₂)
  exact Set.disjoint_left.mp hdisj h1 h2

/-- A pairwise disjoint family of absorbing sets has pairwise disjoint basins. -/
theorem pairwise_disjoint_basin {ι : Type*} {F : X → X} {H : ι → Set X}
    (habs : ∀ i, IsAbsorbing F (H i))
    (hdisj : Pairwise fun i j ↦ Disjoint (H i) (H j)) :
    Pairwise fun i j ↦ Disjoint (basin F (H i)) (basin F (H j)) :=
  fun _ _ hij ↦ disjoint_basin_of_isAbsorbing (habs _) (habs _) (hdisj hij)

/-- Characteristic functions of pairwise disjoint nonempty subsets are linearly independent over
$\mathbb{C}$. -/
theorem linearIndependent_setIndicator {ι : Type*} {S : ι → Set X}
    (hne : ∀ i, (S i).Nonempty)
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j)) :
    LinearIndependent ℂ (fun i ↦ setIndicator (S i)) := by
  rw [linearIndependent_iff']
  intro s c hsum i hi
  obtain ⟨x, hx⟩ := hne i
  have hev := congrFun hsum x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
  rw [Finset.sum_eq_single i] at hev
  · rw [setIndicator_of_mem hx, mul_one] at hev
    exact hev
  · intro j _ hji
    have hnot : x ∉ S j := (hdisj hji).notMem_of_mem_right hx
    rw [setIndicator_of_notMem hnot, mul_zero]
  · intro hnot; exact absurd hi hnot

/-- The basin characteristic observables $\{\chi_{B(H_i)}\}_{i \in \iota}$ of pairwise disjoint
nonempty absorbing sets form a linearly independent family inside the eigenvalue-$1$ eigenspace
of `stateKoopman F`. -/
theorem linearIndependent_basinIndicator_in_eigenspace {ι : Type*} {F : X → X} {H : ι → Set X}
    (habs : ∀ i, IsAbsorbing F (H i)) (hne : ∀ i, (H i).Nonempty)
    (hdisj : Pairwise fun i j ↦ Disjoint (H i) (H j)) :
    LinearIndependent ℂ
      (fun i : ι ↦ (⟨setIndicator (basin F (H i)),
        (habs i).basinIndicator_mem_eigenspace_one⟩ :
        Module.End.eigenspace (stateKoopman F) (1 : ℂ))) := by
  have hli : LinearIndependent ℂ (fun i ↦ setIndicator (basin F (H i))) :=
    linearIndependent_setIndicator (fun i ↦ basin_nonempty (hne i))
      (pairwise_disjoint_basin habs hdisj)
  exact LinearIndependent.of_comp
    (Module.End.eigenspace (stateKoopman F) (1 : ℂ)).subtype hli

universe u v in
/-- The geometric multiplicity $\mathrm{rank}_{\mathbb{C}} \ker(\mathcal{K} - I)$ of eigenvalue
$1$ for `stateKoopman F` is at least the cardinality of any family of pairwise disjoint nonempty
absorbing regions. -/
theorem card_le_rank_koopmanEigenspace_one {X : Type u} {ι : Type v} {F : X → X} {H : ι → Set X}
    (habs : ∀ i, IsAbsorbing F (H i)) (hne : ∀ i, (H i).Nonempty)
    (hdisj : Pairwise fun i j ↦ Disjoint (H i) (H j)) :
    Cardinal.lift.{u} (Cardinal.mk ι) ≤
      Cardinal.lift.{v} (Module.rank ℂ (Module.End.eigenspace (stateKoopman F) (1 : ℂ))) :=
  (linearIndependent_basinIndicator_in_eigenspace habs hne hdisj).cardinal_lift_le_rank

/-- Finite-dimensional multiplicity bound: for a finite family of pairwise disjoint nonempty
absorbing regions, when the eigenvalue-$1$ eigenspace of `stateKoopman F` is finite-dimensional,
its dimension is at least `Fintype.card ι`. -/
theorem card_le_finrank_koopmanEigenspace_one {ι : Type*} [Fintype ι] {F : X → X} {H : ι → Set X}
    (habs : ∀ i, IsAbsorbing F (H i)) (hne : ∀ i, (H i).Nonempty)
    (hdisj : Pairwise fun i j ↦ Disjoint (H i) (H j))
    [Module.Finite ℂ (Module.End.eigenspace (stateKoopman F) (1 : ℂ))] :
    Fintype.card ι ≤ Module.finrank ℂ (Module.End.eigenspace (stateKoopman F) (1 : ℂ)) :=
  (linearIndependent_basinIndicator_in_eigenspace habs hne hdisj).fintype_card_le_finrank

universe u in
/-- Even with zero designated halting states, on any nonempty space $X$ the constant observable
$1$ yields a nonzero eigenvalue-$1$ eigenfunction, so the multiplicity of $\lambda = 1$ is at
least $1$. -/
theorem one_le_rank_koopmanEigenspace_one {X : Type u} [Nonempty X] (F : X → X) :
    (1 : Cardinal.{u}) ≤ Module.rank ℂ (Module.End.eigenspace (stateKoopman F) (1 : ℂ)) := by
  have habs : ∀ _ : PUnit.{u + 1}, IsAbsorbing F (Set.univ : Set X) := fun _ _ _ ↦ trivial
  have hne : ∀ _ : PUnit.{u + 1}, (Set.univ : Set X).Nonempty := fun _ ↦ Set.univ_nonempty
  have hdisj : Pairwise fun (_ _ : PUnit.{u + 1}) ↦ Disjoint (Set.univ : Set X) Set.univ :=
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  have h := card_le_rank_koopmanEigenspace_one (X := X) (ι := PUnit.{u + 1}) habs hne hdisj
  simpa using h

/-- Continuous-observable composition invariance: when $F : C(X, X)$ is continuous and the basin
$B(H)$ of an absorbing set $H$ is clopen, `(clopenIndicator hB).comp F = clopenIndicator hB`. -/
theorem IsAbsorbing.continuous_basinIndicator_comp {X : Type*} [TopologicalSpace X]
    (F : C(X, X)) {H : Set X} (hH : IsAbsorbing F H) (hB : IsClopen (basin F H)) :
    (clopenIndicator hB).comp F = clopenIndicator hB := by
  ext x
  simpa using congrFun hH.stateKoopman_basinIndicator x

/-- Continuous-observable Koopman invariance: on a compact space $X$, if $H \subseteq X$ is
absorbing under $F : C(X, X)$ and its basin $B(H)$ is clopen, then `koopmanCLM F` fixes the
continuous basin indicator `clopenIndicator hB`. -/
theorem IsAbsorbing.koopmanCLM_clopenIndicator_basin {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {F : C(X, X)} {H : Set X} (hH : IsAbsorbing F H)
    (hB : IsClopen (basin F H)) :
    koopmanCLM F (clopenIndicator hB) = clopenIndicator hB :=
  hH.continuous_basinIndicator_comp F hB

/-- Under the hypotheses of `IsAbsorbing.koopmanCLM_clopenIndicator_basin`, `clopenIndicator hB`
belongs to the eigenvalue-$1$ eigenspace of `(koopmanCLM F).toLinearMap`. -/
theorem IsAbsorbing.clopenIndicator_basin_mem_eigenspace_one {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {F : C(X, X)} {H : Set X} (hH : IsAbsorbing F H)
    (hB : IsClopen (basin F H)) :
    clopenIndicator hB ∈ Module.End.eigenspace (koopmanCLM F).toLinearMap (1 : ℂ) := by
  rw [Module.End.mem_eigenspace_iff, one_smul]
  exact hH.koopmanCLM_clopenIndicator_basin hB

/-- Continuous indicators of pairwise disjoint nonempty clopen sets are linearly independent in
$C(X, \mathbb{C})$. -/
theorem linearIndependent_clopenIndicator {X ι : Type*} [TopologicalSpace X] {S : ι → Set X}
    (hS : ∀ i, IsClopen (S i)) (hne : ∀ i, (S i).Nonempty)
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j)) :
    LinearIndependent ℂ (fun i ↦ clopenIndicator (hS i)) := by
  rw [linearIndependent_iff']
  intro s c hsum i hi
  obtain ⟨x, hx⟩ := hne i
  have hev := congrArg (fun f : C(X, ℂ) ↦ f x) hsum
  simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, ContinuousMap.zero_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hev
  rw [Finset.sum_eq_single i] at hev
  · rw [clopenIndicator_of_mem (hS i) hx, mul_one] at hev
    exact hev
  · intro j _ hji
    have hnot : x ∉ S j := (hdisj hji).notMem_of_mem_right hx
    rw [clopenIndicator_of_notMem (hS j) hnot, mul_zero]
  · intro hnot; exact absurd hi hnot

/-- For pairwise disjoint nonempty absorbing sets $\{H_i\}_{i \in \iota}$ with clopen basins on a
compact space $X$, the continuous basin indicators form a linearly independent family inside the
eigenvalue-$1$ eigenspace of `(koopmanCLM F).toLinearMap`. -/
theorem linearIndependent_clopenIndicator_basin_in_eigenspace {X ι : Type*} [TopologicalSpace X]
    [CompactSpace X] {F : C(X, X)} {H : ι → Set X}
    (habs : ∀ i, IsAbsorbing F (H i)) (hne : ∀ i, (H i).Nonempty)
    (hdisj : Pairwise fun i j ↦ Disjoint (H i) (H j))
    (hB : ∀ i, IsClopen (basin F (H i))) :
    LinearIndependent ℂ
      (fun i : ι ↦ (⟨clopenIndicator (hB i),
        (habs i).clopenIndicator_basin_mem_eigenspace_one (hB i)⟩ :
        Module.End.eigenspace (koopmanCLM F).toLinearMap (1 : ℂ))) := by
  have hli : LinearIndependent ℂ (fun i ↦ clopenIndicator (hB i)) :=
    linearIndependent_clopenIndicator hB (fun i ↦ basin_nonempty (hne i))
      (pairwise_disjoint_basin habs hdisj)
  exact LinearIndependent.of_comp
    (Module.End.eigenspace (koopmanCLM F).toLinearMap (1 : ℂ)).subtype hli

universe u v in
/-- Continuous-observable eigenvalue-$1$ multiplicity bound: on a compact space $X$, for any
family of pairwise disjoint nonempty absorbing sets $\{H_i\}_{i \in \iota}$ whose basins
$B(H_i)$ are clopen, the geometric multiplicity of eigenvalue $1$ for `koopmanCLM F` on
$C(X, \mathbb{C})$ is at least $|\iota|$. -/
theorem card_le_rank_koopmanCLM_eigenspace_one {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {ι : Type v} {F : C(X, X)} {H : ι → Set X}
    (habs : ∀ i, IsAbsorbing F (H i)) (hne : ∀ i, (H i).Nonempty)
    (hdisj : Pairwise fun i j ↦ Disjoint (H i) (H j))
    (hB : ∀ i, IsClopen (basin F (H i))) :
    Cardinal.lift.{u} (Cardinal.mk ι) ≤
      Cardinal.lift.{v}
        (Module.rank ℂ (Module.End.eigenspace (koopmanCLM F).toLinearMap (1 : ℂ))) :=
  (linearIndependent_clopenIndicator_basin_in_eigenspace habs hne hdisj hB).cardinal_lift_le_rank

end AbsorbingAndBasins

/-! ### 4. Concrete automaton and weight-transfer examples -/

section Examples

/-- Non-absorbing two-state deterministic finite automaton (`q₀ →ᵃ q₁`, `q₀ →ᵇ q₀`, `q₁ →ᵃ q₁`,
`q₁ →ᵇ q₀`), with state space `Fin 2` and input alphabet `Fin 2` (`0` = `a`, `1` = `b`). -/
def twoStateAutomatonDFA : DFA (Fin 2) (Fin 2) where
  step _ σ := if σ = 0 then 1 else 0
  start := 0
  accept := {1}

/-- Concrete coarse-grained realization of `twoStateAutomatonDFA` on $X = \mathrm{Fin}\,2$ with
singleton regions $\Omega_q = \{q\}$ and identity input coding $\Theta = \mathrm{id}$. -/
theorem realizesDFA_twoStateAutomaton :
    RealizesDFA (fun (_ : Fin 2) (u : Fin 2) ↦ if u = 0 then (1 : Fin 2) else 0)
      (fun q : Fin 2 ↦ ({q} : Set (Fin 2))) id twoStateAutomatonDFA := by
  refine ⟨⟨fun _ _ hij ↦ Set.disjoint_singleton.mpr hij, ?_⟩, fun _ _ _ _ _ hu ↦ ?_⟩
  · ext x; simp
  · subst hu; rfl

/-- From state $q_0$ (`0 : Fin 2`) under input $a$ (`0 : Fin 2`) in `twoStateAutomatonDFA`,
$(\mathcal{K} g_{q_1})(q_0, a) = 1$ and $(\mathcal{K} g_{q_0})(q_0, a) = 0$. -/
theorem twoStateAutomaton_step_a :
    drivenKoopman (fun (_ : Fin 2) (u : Fin 2) ↦ if u = 0 then (1 : Fin 2) else 0)
      (setIndicator ({1} : Set (Fin 2))) (0, 0) = 1 ∧
    drivenKoopman (fun (_ : Fin 2) (u : Fin 2) ↦ if u = 0 then (1 : Fin 2) else 0)
      (setIndicator ({0} : Set (Fin 2))) (0, 0) = 0 := by
  simp

/-- From state $q_0$ (`0 : Fin 2`) under input $b$ (`1 : Fin 2`) in `twoStateAutomatonDFA`, the
driven Koopman action preserves $g_{q_0}$ on $\{q_0\}$, reflecting the self-loop at $q_0$. -/
theorem twoStateAutomaton_step_b :
    drivenKoopman (fun (_ : Fin 2) (u : Fin 2) ↦ if u = 0 then (1 : Fin 2) else 0)
      (setIndicator ({0} : Set (Fin 2))) (0, 1) = setIndicator ({0} : Set (Fin 2)) 0 ∧
    drivenKoopman (fun (_ : Fin 2) (u : Fin 2) ↦ if u = 0 then (1 : Fin 2) else 0)
      (setIndicator ({0} : Set (Fin 2))) (0, 1) = 1 := by
  simp

/-- Two-state deterministic finite automaton (`q₀ →ᵃ q₁`, `q₀ →ᵇ q₀`, `q₁ →ᵃ q₁`, `q₁ →ᵇ q₁`)
with no designated accepting states, in which state $q_1$ (`1 : Fin 2`) is absorbing under all
inputs. -/
def absorbingTwoStateDFA : DFA (Fin 2) (Fin 2) where
  step q σ := if q = 1 ∨ σ = 0 then 1 else 0
  start := 0
  accept := ∅

/-- Coarse-grained realization of `absorbingTwoStateDFA` on `Fin 2`, together with verification
that region $\{1\}$ is driven-absorbing under all inputs (`IsDrivenAbsorbing`). -/
theorem realizesDFA_absorbingTwoState :
    let F : Fin 2 → Fin 2 → Fin 2 := fun x u ↦ if x = 1 ∨ u = 0 then 1 else 0
    RealizesDFA F (fun q : Fin 2 ↦ ({q} : Set (Fin 2))) id absorbingTwoStateDFA ∧
      IsDrivenAbsorbing F ({1} : Set (Fin 2)) ∧
      ∀ u : Fin 2, drivenKoopman F (setIndicator ({1} : Set (Fin 2))) (1, u) = 1 := by
  intro F
  have hR : RealizesDFA F (fun q : Fin 2 ↦ ({q} : Set (Fin 2))) id absorbingTwoStateDFA := by
    refine ⟨⟨fun _ _ hij ↦ Set.disjoint_singleton.mpr hij, ?_⟩, fun q σ x u hx hu ↦ ?_⟩
    · ext y; simp
    · subst hu
      have hx_eq : x = q := Set.mem_singleton_iff.mp hx
      subst hx_eq
      rfl
  have habs : IsDrivenAbsorbing F ({1} : Set (Fin 2)) := by
    intro u x hx
    have hx1 : x = 1 := Set.mem_singleton_iff.mp hx
    subst hx1
    simp [F]
  exact ⟨hR, habs, fun u ↦ habs.drivenKoopman_setIndicator_eq_one_of_mem rfl u⟩

/-- Transient-to-halting Koopman weight transfer: for a coarse-grained two-region partition
$\{\Omega_1, \Omega_{\mathrm{halt}}\}$ of $X$ where $\Omega_{\mathrm{halt}}$ is absorbing under
$F : X \to X$ and every trajectory starting in $\Omega_1$ enters $\Omega_{\mathrm{halt}}$ within
at most $N$ steps, the $N$-th Koopman iterate annihilates $\chi_{\Omega_1}$ and sends
$\chi_{\Omega_{\mathrm{halt}}}$ to the constant-$1$ observable across all of $X$. -/
theorem transientToHalting_weight_transfer {X : Type*} {F : X → X} {Ω₁ Ω_halt : Set X} {N : ℕ}
    (hpart : IsCoarsePartition (fun b : Bool ↦ if b then Ω_halt else Ω₁))
    (habs : IsAbsorbing F Ω_halt)
    (htrans : ∀ x ∈ Ω₁, ∃ n ≤ N, F^[n] x ∈ Ω_halt) :
    ((stateKoopman F) ^ N) (setIndicator Ω₁) = 0 ∧
      ((stateKoopman F) ^ N) (setIndicator Ω_halt) = 1 := by
  have hdisj : Disjoint Ω_halt Ω₁ := by
    simpa using hpart.1 (by decide : true ≠ false)
  have hall : ∀ x : X, F^[N] x ∈ Ω_halt := fun x ↦ by
    have hcov : x ∈ ⋃ b : Bool, (if b then Ω_halt else Ω₁) := hpart.2.symm ▸ Set.mem_univ x
    rcases Set.mem_iUnion.mp hcov with ⟨b, hb⟩
    cases b
    · obtain ⟨n, hnN, hmem⟩ := htrans x (by simpa using hb)
      exact habs.iterate_mem_of_le hmem hnN
    · exact habs.iterate N (by simpa using hb)
  refine ⟨?_, ?_⟩
  · ext x
    have hnot : F^[N] x ∉ Ω₁ := hdisj.notMem_of_mem_left (hall x)
    rw [stateKoopman_pow_apply, Pi.zero_apply, setIndicator_of_notMem hnot]
  · ext x
    rw [stateKoopman_pow_apply, Pi.one_apply, setIndicator_of_mem (hall x)]

/-- Three-state discrete witness with two distinct absorbing halting states $q_1, q_2$ and one
transient state $q_0$ flowing into $q_1$, for which the eigenvalue-$1$ eigenspace has dimension
at least $2$. -/
theorem twoHaltingStates_finrank_ge_two :
    let F : Fin 3 → Fin 3 := fun x ↦ if x = 0 then 1 else x
    let H : Fin 2 → Set (Fin 3) := fun i ↦ if i = 0 then {1} else {2}
    (∀ i, IsAbsorbing F (H i)) ∧ (∀ i, (H i).Nonempty) ∧
      (Pairwise fun i j ↦ Disjoint (H i) (H j)) ∧
      2 ≤ Module.finrank ℂ (Module.End.eigenspace (stateKoopman F) (1 : ℂ)) := by
  intro F H
  have habs : ∀ i, IsAbsorbing F (H i) := by
    intro i x hx
    fin_cases i
    · have hx1 : x = 1 := by simpa [H] using hx
      subst hx1; simp [F, H]
    · have hx2 : x = 2 := by simpa [H] using hx
      subst hx2; simp [F, H]
  have hne : ∀ i, (H i).Nonempty := by
    intro i; fin_cases i
    · exact ⟨1, by simp [H]⟩
    · exact ⟨2, by simp [H]⟩
  have hdisj : Pairwise fun i j ↦ Disjoint (H i) (H j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [H]
    · simp [H]
    · exact absurd rfl hij
  refine ⟨habs, hne, hdisj, ?_⟩
  simpa using card_le_finrank_koopmanEigenspace_one habs hne hdisj

end Examples

end Papers.arxiv_2510_05863

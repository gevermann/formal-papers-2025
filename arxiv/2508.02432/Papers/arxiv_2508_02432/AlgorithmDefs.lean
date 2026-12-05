module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Liu, "Descent sets of cyclic
   permutations in types B and D", arXiv:2508.02432, https://arxiv.org/abs/2508.02432. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_02432.CanonicalCycles

/-!
# Algorithms 1 and 2, Bijection Maps, and Order/Swap Invariant Predicates

This module formalizes the forward algorithm $\phi : \mathfrak{C}_{B, n + 1}^+ \to B_n$
(Algorithm 1), the descent-preserving map $\Phi : \mathfrak{C}_{B, n + 1} \to B_n$, the reverse
algorithm $\psi : B_n \to \mathfrak{C}_{B, n + 1}^+$ (Algorithm 2) and Type-$D$/complement inverses
$\Psi_{\mathfrak{C}_{D, n + 1}}, \Psi_{\overline{\mathfrak{C}_{D, n + 1}}}$, the order properties
(A)–(D) and swap properties (I)–(IV), and Examples 3.4, 3.5, 3.33, and 3.34 from Sections 3–4 of
Kevin Liu, *Descent sets of cyclic permutations in types B and D* (`arXiv:2508.02432`).

## Main declarations

- `Papers.«arxiv-2508.02432».desSymmDiff`, `Papers.«arxiv-2508.02432».swapPred`: symmetric
  difference $\mathrm{Des}_\Delta(\pi, \sigma)$ and swap predicate $P_{\pi, \sigma}(x, y)$.
- `Papers.«arxiv-2508.02432».phi`, `Papers.«arxiv-2508.02432».Phi`: Algorithm 1 and the four-branch
  descent-preserving map $\Phi : \mathfrak{C}_{B, n + 1} \to B_n$.
- `Papers.«arxiv-2508.02432».psi`, `Papers.«arxiv-2508.02432».PsiD`,
  `Papers.«arxiv-2508.02432».PsiDCompl`: Algorithm 2 and inverse maps on $B_n$.
- `Papers.«arxiv-2508.02432».OrderProperties`, `Papers.«arxiv-2508.02432».SwapProperties`:
  inductive invariants (A)–(D) and (I)–(IV) of Algorithm 1.

## Source correspondence

- `main.tex` (`arXiv:2508.02432`):
  - Section 3.1 (`\label{sec:algorithm_on_cycles}`), lines 288–404.
  - Section 3.2 (`\label{sec:for_loop}`), lines 473–530.
  - Section 3.3 (`\label{sec:descent_preserving_map}`), lines 786–817.
  - Section 4.1 (`\label{sec:inverse_algorithm}`), lines 844–881, and Section 4.2, lines 1061–1078.
-/

public section

namespace Papers.arxiv_2508_02432

section SwapPredicateAndCyclePositions

/-- Symmetric difference $\mathrm{Des}_\Delta(\pi, \sigma) = \mathrm{Des}(\pi) \mathbin{\Delta}
\mathrm{Des}(\sigma)$ (`main.tex:289-290`). -/
@[expose] def desSymmDiff {m k : ℕ} (π : SignedPerm m) (σ : SignedPerm k) : Finset ℕ :=
  symmDiff (descentSet π) (descentSet σ)

lemma desSymmDiff_def {m k : ℕ} (π : SignedPerm m) (σ : SignedPerm k) :
    desSymmDiff π σ = symmDiff (descentSet π) (descentSet σ) := rfl

@[simp, grind =] theorem mem_desSymmDiff_iff {m k : ℕ} (π : SignedPerm m) (σ : SignedPerm k)
    (d : ℕ) : d ∈ desSymmDiff π σ ↔ (d ∈ descentSet π ↔ d ∉ descentSet σ) := by
  rw [desSymmDiff_def, Finset.mem_symmDiff]
  tauto

/-- Boolean swap predicate $P_{\pi, \sigma}(x, y)$ (`main.tex:292-295`): `true` iff $|x - y| = 1$
and $\min\{x, y\} \in \mathrm{Des}_\Delta(\pi, \sigma) \cap \{1, \dots, n - 1\}$. -/
@[expose] def swapPred {m : ℕ} (n : ℕ) (π : SignedPerm m) (σ : SignedPerm n) (x y : ℕ) : Bool :=
  decide ((x + 1 = y ∨ y + 1 = x) ∧ (1 ≤ min x y ∧ min x y ≤ n - 1) ∧ min x y ∈ desSymmDiff π σ)

@[simp] theorem swapPred_eq_true_iff {m : ℕ} (n : ℕ) (π : SignedPerm m) (σ : SignedPerm n)
    (x y : ℕ) : swapPred n π σ x y = true ↔
      (x + 1 = y ∨ y + 1 = x) ∧ (1 ≤ min x y ∧ min x y ≤ n - 1) ∧ min x y ∈ desSymmDiff π σ := by
  simp only [swapPred, decide_eq_true_eq]

theorem swapPred_comm {m : ℕ} (n : ℕ) (π : SignedPerm m) (σ : SignedPerm n) (x y : ℕ) :
    swapPred n π σ x y = swapPred n π σ y x := by
  simp only [swapPred, min_comm x y]
  congr 1
  exact propext ⟨by tauto, by tauto⟩

@[simp] theorem swapPred_zero_left {m : ℕ} (n : ℕ) (π : SignedPerm m) (σ : SignedPerm n)
    (y : ℕ) : swapPred n π σ 0 y = false := by
  simp [swapPred]

@[simp] theorem swapPred_zero_right {m : ℕ} (n : ℕ) (π : SignedPerm m) (σ : SignedPerm n)
    (x : ℕ) : swapPred n π σ x 0 = false := by
  simp [swapPred]

/-- First entry $\sigma_{j + 1, 1}$ of 0-indexed cycle `j` in `cs` (`0` if out of bounds). -/
@[expose] def cycleHead (cs : List (List ℤ)) (j : ℕ) : ℤ :=
  (cs.getD j []).getD 0 0

/-- Last (rightmost) entry $\sigma_{j + 1, \ell_{j + 1}}$ of 0-indexed cycle `j` in `cs`. -/
@[expose] def cycleLast (cs : List (List ℤ)) (j : ℕ) : ℤ :=
  let c := cs.getD j []
  c.getD (c.length - 1) 0

/-- Position `p = (j, r)` is the rightmost position of cycle `j` in `cs`. -/
@[expose] def IsLastPos (cs : List (List ℤ)) (p : ℕ × ℕ) : Prop :=
  p ∈ allPositions cs ∧ p.2 + 1 = (cs.getD p.1 []).length

/-- Position `p = (j, r)` is a non-last position of cycle `j` in `cs`. -/
@[expose] def IsNonLastPos (cs : List (List ℤ)) (p : ℕ × ℕ) : Prop :=
  p ∈ allPositions cs ∧ p.2 + 1 < (cs.getD p.1 []).length

theorem isLastPos_or_isNonLastPos {cs : List (List ℤ)} {p : ℕ × ℕ} (hp : p ∈ allPositions cs) :
    IsLastPos cs p ∨ IsNonLastPos cs p := by
  have hlt := ((mem_allPositions_iff cs p).mp hp).2
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
  · exact Or.inl ⟨hp, heq⟩
  · exact Or.inr ⟨hp, hlt'⟩

theorem not_isLastPos_and_isNonLastPos {cs : List (List ℤ)} {p : ℕ × ℕ} :
    ¬ (IsLastPos cs p ∧ IsNonLastPos cs p) := by
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  omega

theorem entryAt_of_isLastPos {cs : List (List ℤ)} {p : ℕ × ℕ} (hp : IsLastPos cs p) :
    entryAt cs p = cycleLast cs p.1 := by
  have heq : p.2 = (cs.getD p.1 []).length - 1 := by have := hp.2; omega
  simp [entryAt, cycleLast, heq]

theorem nextAtPos_of_isLastPos {cs : List (List ℤ)} {p : ℕ × ℕ} (hp : IsLastPos cs p) :
    nextAtPos cs p = cycleHead cs p.1 := by
  simp only [nextAtPos, cycleHead]
  rw [hp.2, List.getD_eq_getElem?_getD, List.getElem?_eq_none le_rfl, Option.getD_none]

theorem nextAtPos_of_isNonLastPos {cs : List (List ℤ)} {p : ℕ × ℕ} (hp : IsNonLastPos cs p) :
    nextAtPos cs p = entryAt cs (p.1, p.2 + 1) := by
  let c := cs.getD p.1 []
  have h : p.2 + 1 < c.length := hp.2
  change c.getD (p.2 + 1) (c.getD 0 0) = c.getD (p.2 + 1) 0
  simp [List.getD_eq_getElem?_getD, h]

end SwapPredicateAndCyclePositions

section AlgorithmsAndMaps

/-- Initial cycle decomposition at line `\ref{line:starting}` of Algorithm 1 (`main.tex:319-321`),
obtained by expressing $\pi$ with $n + 1$ last and splitting the prefix of length $n$ at strict
left-to-right maxima. -/
@[expose] def alg1InitCycles (n : ℕ) (π : SignedPerm (n + 1)) : List (List ℤ) :=
  ltrMaximaSplit (singleCycleWithLastMax π).dropLast

/-- Choice of $\epsilon \in \{-1, 1\}$ at line `\ref{line:if0}` of Algorithm 1 (`main.tex:327`). -/
@[expose] def alg1ChooseEps (n : ℕ) (π : SignedPerm (n + 1)) (cs : List (List ℤ)) (z : ℤ) : ℤ :=
  let σ := cycleDecompToSignedPerm n cs
  let az := z.natAbs
  let am := (z - 1).natAbs
  let ap := (z + 1).natAbs
  let pm := swapPred n π σ az am
  let pp := swapPred n π σ az ap
  if pm && pp then
    if evalSigned π am < evalSigned π ap then 1 else -1
  else if pp then 1 else -1

/-- Inner `while` loop (`\ref{line:whileloop2}`, `main.tex:332-339`) of Algorithm 1 with explicit
list of swapped `(ax, ay)` pairs, bounded by `fuel` (`n` suffices since swapped positions move
strictly leftward in cycle `j` of length $\le n$). -/
@[expose] def alg1While2WithPairs (n : ℕ) (π : SignedPerm (n + 1)) (j : ℕ) :
    ℕ → List (List ℤ) → ℕ → ℕ → List (List ℤ) × List (ℕ × ℕ)
  | 0, cs, _, _ => (cs, [])
  | fuel + 1, cs, ax, ay =>
    if ax = ay then (cs, [])
    else if swapPred n π (cycleDecompToSignedPerm n cs) ax ay then
      let firstAbs := (cycleHead cs j).natAbs
      let px? := findPos? cs ax
      let py? := findPos? cs ay
      let cs1 := swapEntries cs ax ay
      if ax = firstAbs ∨ ay = firstAbs then (cs1, [(ax, ay)])
      else match px?, py? with
        | some px, some py =>
          let nextAx := (prevAtPos cs1 px).natAbs
          let nextAy := (prevAtPos cs1 py).natAbs
          let (cs2, rest) := alg1While2WithPairs n π j fuel cs1 nextAx nextAy
          (cs2, (ax, ay) :: rest)
        | _, _ => (cs1, [(ax, ay)])
    else (cs, [])

/-- Resulting cycle decomposition of the inner `while` loop (`\ref{line:whileloop2}`) of
Algorithm 1. -/
@[expose] def alg1While2 (n : ℕ) (π : SignedPerm (n + 1)) (j fuel : ℕ) (cs : List (List ℤ))
    (ax ay : ℕ) : List (List ℤ) :=
  (alg1While2WithPairs n π j fuel cs ax ay).1

/-- Outer `while` loop (`\ref{line:whileloop1}`, `main.tex:328-341`) of Algorithm 1, recording
every intermediate state `(cs, pairs)` together with cumulative swapped absolute values. -/
@[expose] def alg1While1Steps (n : ℕ) (π : SignedPerm (n + 1)) (j : ℕ) (ε : ℤ) :
    ℕ → List (List ℤ) → List (List (List ℤ) × List (ℕ × ℕ))
  | 0, _ => []
  | fuel + 1, cs =>
    let z := cycleLast cs j
    let az := z.natAbs
    let ay := (z + ε).natAbs
    if swapPred n π (cycleDecompToSignedPerm n cs) az ay then
      let (cs1, pairs) := alg1While2WithPairs n π j n cs az ay
      (cs, pairs) :: alg1While1Steps n π j ε fuel cs1
    else []

/-- Outer `while` loop (`\ref{line:whileloop1}`, `main.tex:328-341`) of Algorithm 1 returning the
final cycle decomposition of iteration `j`. -/
@[expose] def alg1While1 (n : ℕ) (π : SignedPerm (n + 1)) (j : ℕ) (ε : ℤ) :
    ℕ → List (List ℤ) → List (List ℤ)
  | 0, cs => cs
  | fuel + 1, cs =>
    let z := cycleLast cs j
    let az := z.natAbs
    let ay := (z + ε).natAbs
    if swapPred n π (cycleDecompToSignedPerm n cs) az ay then
      let cs1 := alg1While2 n π j n cs az ay
      alg1While1 n π j ε fuel cs1
    else cs

/-- Single iteration `j` of the `for` loop (`\ref{line:forloop}`, `main.tex:322-343`) of
Algorithm 1. -/
@[expose] def alg1ForStep (n : ℕ) (π : SignedPerm (n + 1)) (j : ℕ)
    (cs : List (List ℤ)) : List (List ℤ) :=
  let z := cycleLast cs j
  let σ := cycleDecompToSignedPerm n cs
  let pm := swapPred n π σ z.natAbs (z - 1).natAbs
  let pp := swapPred n π σ z.natAbs (z + 1).natAbs
  if pm || pp then
    let ε := alg1ChooseEps n π cs z
    alg1While1 n π j ε n cs
  else cs

/-- Sequence of `while`-loop states $\sigma^{(j, 0)}, \dots, \sigma^{(j, h)}$ (`main.tex:891-894`)
within iteration `j` of Algorithm 1 starting from `cs`. -/
@[expose] def alg1IterStates (n : ℕ) (π : SignedPerm (n + 1)) (j : ℕ)
    (cs : List (List ℤ)) : List (List (List ℤ)) :=
  let z := cycleLast cs j
  let σ := cycleDecompToSignedPerm n cs
  let pm := swapPred n π σ z.natAbs (z - 1).natAbs
  let pp := swapPred n π σ z.natAbs (z + 1).natAbs
  if pm || pp then
    let ε := alg1ChooseEps n π cs z
    let steps := alg1While1Steps n π j ε n cs
    (steps.map Prod.fst) ++ [alg1While1 n π j ε n cs]
  else [cs]

/-- Run all `m` iterations of the `for` loop of Algorithm 1 (`main.tex:322-343`). -/
@[expose] def alg1Cycles (n : ℕ) (π : SignedPerm (n + 1)) : List (List ℤ) :=
  let init := alg1InitCycles n π
  (List.range init.length).foldl (fun cs j ↦ alg1ForStep n π j cs) init

/-- Cycle decomposition $\sigma^{(j)}$ at the start of 0-indexed `for`-loop iteration `j`
($0 \le j \le m$) of Algorithm 1 (`main.tex:883-884`). -/
@[expose] def alg1StartOfFor (n : ℕ) (π : SignedPerm (n + 1)) (j : ℕ) : List (List ℤ) :=
  let init := alg1InitCycles n π
  (List.range j).foldl (fun cs idx ↦ alg1ForStep n π idx cs) init

/-- Forward map $\phi : \mathfrak{C}_{B, n + 1}^+ \to B_n$ defined by Algorithm 1
(`Definition 3.3`, `\label{def:phi}`, `main.tex:310-345`). -/
@[expose] def phi (n : ℕ) (π : SignedPerm (n + 1)) : SignedPerm n :=
  cycleDecompToSignedPerm n (alg1Cycles n π)

/-- Descent-preserving map $\Phi : \mathfrak{C}_{B, n + 1} \to B_n$ (`Definition 3.32`,
`main.tex:786-793`), branching on whether $+(n + 1)$ or $-(n + 1)$ appears in $\pi$ and whether
$0 \in \mathrm{Des}_\Delta$. -/
@[expose] def Phi (n : ℕ) (π : SignedPerm (n + 1)) : SignedPerm n :=
  if ¬ π.IsNegative (π.perm⁻¹ (Fin.last n)) then
    let σ := phi n π
    if 0 ∈ desSymmDiff π σ then flipOnePerm n * σ else σ
  else
    let σ := negPerm (phi n (negPerm π))
    if 0 ∈ desSymmDiff π σ then negPerm (flipOnePerm n * phi n (negPerm π)) else σ

theorem Phi_of_mem_pos {n : ℕ} {π : SignedPerm (n + 1)} (hπ : π ∈ cyclicSignedPermsPos n) :
    Phi n π = if 0 ∈ desSymmDiff π (phi n π) then flipOnePerm n * phi n π else phi n π := by
  have hnot : ¬ π.IsNegative (π.perm⁻¹ (Fin.last n)) := ((mem_cyclicSignedPermsPos_iff π).mp hπ).2
  rw [Phi, ite_eq_left hnot]

theorem Phi_of_mem_neg {n : ℕ} {π : SignedPerm (n + 1)} (hπ : π ∈ cyclicSignedPermsNeg n) :
    Phi n π =
      if 0 ∈ desSymmDiff π (negPerm (phi n (negPerm π))) then
        negPerm (flipOnePerm n * phi n (negPerm π))
      else negPerm (phi n (negPerm π)) := by
  have hneg : π.IsNegative (π.perm⁻¹ (Fin.last n)) := ((mem_cyclicSignedPermsNeg_iff π).mp hπ).2
  rw [Phi, ite_eq_right (not_not.mpr hneg)]

/-- Choice of $\epsilon \in \{-1, 1\}$ in Algorithm 2 (`main.tex:862`): picks $\epsilon$ with
$P_{\pi, \sigma}(|z|, |z + \epsilon|) = \texttt{True}$ and $\pi(|z + \epsilon|)$ smallest. -/
@[expose] def alg2ChooseEps (n : ℕ) (σ : SignedPerm n) (cs : List (List ℤ)) (z : ℤ) : ℤ :=
  let π := cycleDecompToSignedPerm (n + 1) [concatWithMax n cs]
  let az := z.natAbs
  let am := (z - 1).natAbs
  let ap := (z + 1).natAbs
  let pm := swapPred n π σ az am
  let pp := swapPred n π σ az ap
  if pm && pp then
    if evalSigned π ap < evalSigned π am then 1 else -1
  else if pp then 1 else -1

/-- Inner `while` loop (`\ref{alg3:whileloop2}`, `main.tex:867-875`) of Algorithm 2. -/
@[expose] def alg2While2 (n : ℕ) (σ : SignedPerm n) (j : ℕ) :
    ℕ → List (List ℤ) → ℕ → ℕ → List (List ℤ)
  | 0, cs, _, _ => cs
  | fuel + 1, cs, ax, ay =>
    if ax = ay then cs
    else
      let π := cycleDecompToSignedPerm (n + 1) [concatWithMax n cs]
      if swapPred n π σ ax ay then
        let firstAbs := (cycleHead cs j).natAbs
        let px? := findPos? cs ax
        let py? := findPos? cs ay
        let cs1 := swapEntries cs ax ay
        if ax = firstAbs ∨ ay = firstAbs then cs1
        else match px?, py? with
          | some px, some py =>
            alg2While2 n σ j fuel cs1 (prevAtPos cs1 px).natAbs (prevAtPos cs1 py).natAbs
          | _, _ => cs1
      else cs

/-- Outer `while` loop (`\ref{alg3:whileloop1}`, `main.tex:863-877`) of Algorithm 2. -/
@[expose] def alg2While1 (n : ℕ) (σ : SignedPerm n) (j : ℕ) (ε : ℤ) :
    ℕ → List (List ℤ) → List (List ℤ)
  | 0, cs => cs
  | fuel + 1, cs =>
    let z := cycleLast cs j
    let π := cycleDecompToSignedPerm (n + 1) [concatWithMax n cs]
    if swapPred n π σ z.natAbs (z + ε).natAbs then
      let cs1 := alg2While2 n σ j n cs z.natAbs (z + ε).natAbs
      alg2While1 n σ j ε fuel cs1
    else cs

/-- Single iteration `j` of the reverse `for` loop (`main.tex:857-879`) of Algorithm 2. -/
@[expose] def alg2ForStep (n : ℕ) (σ : SignedPerm n) (j : ℕ)
    (cs : List (List ℤ)) : List (List ℤ) :=
  let z := cycleLast cs j
  let π := cycleDecompToSignedPerm (n + 1) [concatWithMax n cs]
  let pm := swapPred n π σ z.natAbs (z - 1).natAbs
  let pp := swapPred n π σ z.natAbs (z + 1).natAbs
  if pm || pp then
    let ε := alg2ChooseEps n σ cs z
    alg2While1 n σ j ε n cs
  else cs

/-- Run all reverse iterations $j = m - 1, \dots, 1$ (0-indexed: `m - 2` down to `0`) of
Algorithm 2 (`main.tex:853-880`). -/
@[expose] def alg2Cycles (n : ℕ) (σ : SignedPerm n) : List (List ℤ) :=
  let init := canonicalCycleDecomp σ
  ((List.range (init.length - 1)).reverse).foldl (fun cs j ↦ alg2ForStep n σ j cs) init

/-- Reverse map $\psi : B_n \to \mathfrak{C}_{B, n + 1}^+$ defined by Algorithm 2
(`Definition 4.1`, `main.tex:844-881`). -/
@[expose] def psi (n : ℕ) (σ : SignedPerm n) : SignedPerm (n + 1) :=
  cycleDecompToSignedPerm (n + 1) [concatWithMax n (alg2Cycles n σ)]

/-- Six-case Type-$D$ inverse map $\Psi_{\mathfrak{C}_{D, n + 1}} : B_n \to \mathfrak{C}_{D, n + 1}$
(`Definition 4.11`, `main.tex:1061-1070`). -/
@[expose] def PsiD (n : ℕ) (σ : SignedPerm n) : SignedPerm (n + 1) :=
  let v1 := evalSigned σ 1
  let evenNeg := decide (Even (negStat σ))
  if v1 = 1 then
    if evenNeg then psi n σ else psi n (flipOnePerm n * σ)
  else if v1 = -1 then
    if evenNeg then negPerm (psi n (negPerm (flipOnePerm n * σ)))
    else negPerm (psi n (negPerm σ))
  else
    if evenNeg then psi n σ else negPerm (psi n (negPerm σ))

/-- Six-case Type-$D$-complement inverse map
$\Psi_{\overline{\mathfrak{C}_{D, n + 1}}} : B_n \to \overline{\mathfrak{C}_{D, n + 1}}$
(`Definition 4.11`, `main.tex:1070-1078`). -/
@[expose] def PsiDCompl (n : ℕ) (σ : SignedPerm n) : SignedPerm (n + 1) :=
  let v1 := evalSigned σ 1
  let evenNeg := decide (Even (negStat σ))
  if v1 = 1 then
    if evenNeg then psi n (flipOnePerm n * σ) else psi n σ
  else if v1 = -1 then
    if evenNeg then negPerm (psi n (negPerm σ))
    else negPerm (psi n (negPerm (flipOnePerm n * σ)))
  else
    if evenNeg then negPerm (psi n (negPerm σ)) else psi n σ

/-- Examples 3.4 and 3.33 (`main.tex:349-355, 796-802`): verification of $\phi(\pi)$, $\Phi(\pi)$,
and $\psi(\phi(\pi)) = \pi$ on $\pi = (-4, -1, 2, 5, -3, -6, 7) \in \mathfrak{C}_{B, 7}^+$. -/
theorem example_ex35_ex39_verified :
    let π : SignedPerm 7 := ofOneLine ![2, 5, -6, -1, -3, 7, -4]
    descentSet π = {2, 4, 6} ∧
    alg1InitCycles 6 π = [[-4], [-1], [2], [5, -3, -6]] ∧
    alg1Cycles 6 π = [[-5], [-1], [2], [4, -3, -6]] ∧
    phi 6 π = ofOneLine ![-1, 2, -6, -3, -5, 4] ∧
    descentSet (phi 6 π) = {0, 2, 4} ∧
    Phi 6 π = ofOneLine ![1, 2, -6, -3, -5, 4] ∧
    descentSet (Phi 6 π) = {2, 4} ∧
    psi 6 (phi 6 π) = π := by
  intro π
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hcan : canonicalCycleDecomp (phi 6 π) = [[-5], [-1], [2], [4, -3, -6]] :=
    (eq_canonicalCycleDecomp_of_isCanonicalCycleDecomp (by decide) (by decide)).symm
  unfold psi alg2Cycles
  rw [hcan]
  decide

/-- Example 3.5 (`main.tex:358-403`): verification of initial cycles, final cycles, $\phi(\pi)$,
descent preservation, and $\psi(\phi(\pi)) = \pi$ on $\pi \in \mathfrak{C}_{B, 13}^+$. -/
theorem example_ex36_verified :
    let π : SignedPerm 13 := ofOneLine ![-4, -3, 7, 8, 10, 11, -5, -6, 13, 12, 2, 9, 1]
    descentSet π = {0, 6, 7, 9, 10, 12} ∧
    alg1InitCycles 12 π = [[1, -4], [8, -6], [11, 2, -3, 7, -5, 10], [12, 9]] ∧
    alg1Cycles 12 π = [[2, -3], [7, -4], [11, 1, -5, 8, -6, 10], [12, 9]] ∧
    phi 12 π = ofOneLine ![-5, -3, 2, 7, 8, 10, -4, -6, 12, 11, 1, 9] ∧
    descentSet (phi 12 π) = {0, 6, 7, 9, 10} ∧
    psi 12 (phi 12 π) = π := by
  intro π
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hcan : canonicalCycleDecomp (phi 12 π) =
      [[2, -3], [7, -4], [11, 1, -5, 8, -6, 10], [12, 9]] :=
    (eq_canonicalCycleDecomp_of_isCanonicalCycleDecomp (by decide) (by decide)).symm
  unfold psi alg2Cycles
  rw [hcan]
  decide

/-- Example 3.34 (`main.tex:804-817`): verification of $\Phi(\pi) = -\phi(-\pi)$ on
$\pi = (3, 4, 8, -1, 5, 7, 2, -6, -9) \in \mathfrak{C}_{B, 9}^-$. -/
theorem example_ex310_verified :
    let π : SignedPerm 9 := ofOneLine ![5, -6, 4, 8, 7, -9, 2, -1, 3]
    singleCycleWithLastMax (negPerm π) = [-3, -4, -8, 1, -5, -7, -2, 6, 9] ∧
    descentSet π = {1, 4, 5, 7} ∧
    descentSet (negPerm π) = {0, 2, 3, 6, 8} ∧
    alg1InitCycles 8 (negPerm π) = [[-3, -4, -8], [1, -5, -7, -2], [6]] ∧
    alg1Cycles 8 (negPerm π) = [[-3, -5, -7], [1, -4, -8, -2], [6]] ∧
    Phi 8 π = ofOneLine ![4, -1, 5, 8, 7, -6, 3, 2] ∧
    descentSet (Phi 8 π) = {1, 4, 5, 7} := by
  decide

end AlgorithmsAndMaps

section InvariantsAndInitialProperties

/-- Set $L = \{|\pi_{i_2 - 1}|, \dots, |\pi_{i_{m + 1} - 1}|\}$ of absolute values of rightmost
cycle entries in `cs` (`main.tex:410`). -/
@[expose] def cycleLastAbsSet (cs : List (List ℤ)) : Finset ℕ :=
  ((List.range cs.length).map fun j ↦ (cycleLast cs j).natAbs).toFinset

@[simp] theorem mem_cycleLastAbsSet_iff (cs : List (List ℤ)) (x : ℕ) :
    x ∈ cycleLastAbsSet cs ↔ ∃ j < cs.length, (cycleLast cs j).natAbs = x := by
  simp [cycleLastAbsSet]

/-- Structure packaging the *order properties* (A)–(D) (`Definition 3.8`, `main.tex:473-481`) for a
cycle decomposition `cs` at 0-indexed `for`-loop iteration `j` of Algorithm 1 on $\pi$, relative to
initial cycles `initCs = alg1InitCycles n π` and cumulative swapped absolute values `swapped`. -/
structure OrderProperties (n : ℕ) (π : SignedPerm (n + 1)) (initCs : List (List ℤ)) (j : ℕ)
    (cs : List (List ℤ)) (swapped : Finset ℕ) : Prop where
  isCycleDecomp : IsCycleDecomp n cs
  length_eq : cs.length = initCs.length
  cycle_length_eq : ∀ i < cs.length, (cs.getD i []).length = (initCs.getD i []).length
  /-- Order property (A) (`\label{op:relative}`, `main.tex:476`): within-cycle relative order
  matches `initCs`, and the first entry of each cycle is strictly largest in that cycle. -/
  op_relative :
    (∀ i < cs.length, ∀ r₁ < (cs.getD i []).length, ∀ r₂ < (cs.getD i []).length,
      (entryAt cs (i, r₁) < entryAt cs (i, r₂) ↔
        entryAt initCs (i, r₁) < entryAt initCs (i, r₂))) ∧
    (∀ i < cs.length, ∀ r, 1 ≤ r → r < (cs.getD i []).length →
      entryAt cs (i, r) < cycleHead cs i)
  /-- Order property (B) (`\label{op:first}`, `main.tex:477`): cycle heads strictly increase, and
  `cycleHead cs i` is at least every entry in cycles `0, ..., i`. -/
  op_first :
    (∀ i₁ i₂, i₁ < i₂ → i₂ < cs.length → cycleHead cs i₁ < cycleHead cs i₂) ∧
    (∀ i < cs.length, ∀ i₀ ≤ i, ∀ r < (cs.getD i₀ []).length,
      entryAt cs (i₀, r) ≤ cycleHead cs i)
  /-- Order property (C) (`\label{op:large}`, `main.tex:478`): for `a ∈ [n]` and `k ≥ j + 1`,
  `π(a) > π_{k,1} ↔ σ(a) ≥ σ_{k,1}` with equality iff `±a` is last in `σ_k`, and `a ∉ swapped`. -/
  op_large :
    ∀ a, 1 ≤ a → a ≤ n → ∀ k, j + 1 ≤ k → k < cs.length →
      let σ := cycleDecompToSignedPerm n cs
      (cycleHead initCs k < evalSigned π a ↔ cycleHead cs k ≤ evalSigned σ a) ∧
      (cycleHead cs k ≤ evalSigned σ a →
        ((evalSigned σ a = cycleHead cs k ↔ (cycleLast cs k).natAbs = a) ∧ a ∉ swapped))
  /-- Order property (D) (`\label{op:descents}`, `main.tex:479`): structure of every
  `d ∈ Des_Δ(π, σ) ∩ [n - 1]`. -/
  op_descents :
    ∀ d, 1 ≤ d → d ≤ n - 1 → d ∈ desSymmDiff π (cycleDecompToSignedPerm n cs) →
      let σ := cycleDecompToSignedPerm n cs
      (∃ p₁ p₂ : ℕ × ℕ, j ≤ p₁.1 ∧ IsLastPos cs p₁ ∧ (entryAt cs p₁).natAbs = d ∧
        p₁.1 < p₂.1 ∧ IsNonLastPos cs p₂ ∧ (entryAt cs p₂).natAbs = d + 1 ∧
        evalSigned π (d + 1) < evalSigned π d ∧ evalSigned σ d < evalSigned σ (d + 1)) ∨
      (∃ p₁ p₂ : ℕ × ℕ, j ≤ p₁.1 ∧ IsLastPos cs p₁ ∧ (entryAt cs p₁).natAbs = d + 1 ∧
        p₁.1 < p₂.1 ∧ IsNonLastPos cs p₂ ∧ (entryAt cs p₂).natAbs = d ∧
        evalSigned π d < evalSigned π (d + 1) ∧ evalSigned σ (d + 1) < evalSigned σ d)

/-- Structure packaging the *swap properties* (I)–(IV) (`Definition 3.11`, `main.tex:516-530`) for
an execution of the inner `while` loop (`\ref{line:whileloop2}`) from `cs` at iteration `j` with
direction `ε ∈ {-1, 1}`. -/
structure SwapProperties (n : ℕ) (π : SignedPerm (n + 1)) (j : ℕ) (cs : List (List ℤ))
    (ε : ℤ) : Prop where
  /-- Swap property (I) (`\label{sp:right}`, `main.tex:519`): every swap exchanges an entry in
  cycle `j` with an entry in a cycle strictly to its right (`p₂.1 > j`). -/
  sp_right :
    let res := alg1While2WithPairs n π j n cs (cycleLast cs j).natAbs (cycleLast cs j + ε).natAbs
    (∀ q ∈ res.2, ∃ p₁ p₂ : ℕ × ℕ, p₁ ∈ allPositions cs ∧ p₂ ∈ allPositions cs ∧
      p₁.1 = j ∧ j < p₂.1 ∧ (entryAt cs p₁).natAbs = q.1 ∧ (entryAt cs p₂).natAbs = q.2) ∧
    (∀ p ∈ allPositions cs, p.1 < j → entryAt res.1 p = entryAt cs p)
  /-- Swap property (II) (`\label{sp:last}`, `main.tex:520`): last entries of cycles `> j` and all
  entries strictly to the right of `±(z + ε)` in `cs` are unaffected by swaps. -/
  sp_last :
    let z := cycleLast cs j
    let res := alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
    let sw := res.2.flatMap fun q ↦ [q.1, q.2]
    (∀ p, IsLastPos cs p → j < p.1 → entryAt res.1 p = entryAt cs p ∧ (entryAt cs p).natAbs ∉ sw) ∧
    (∀ py ∈ allPositions cs, (entryAt cs py).natAbs = (z + ε).natAbs →
      ∀ p ∈ allPositions cs, Prod.Lex (· < ·) (· < ·) py p →
        entryAt res.1 p = entryAt cs p ∧ (entryAt cs p).natAbs ∉ sw)
  /-- Swap property (III) (`\label{sp:large}`, `main.tex:521`): any entry `x` in `cs` with
  `σ(|x|) ≥ σ_{j+1, 1}` is unaffected by swaps. -/
  sp_large :
    let z := cycleLast cs j
    let res := alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
    let sw := res.2.flatMap fun q ↦ [q.1, q.2]
    let σ := cycleDecompToSignedPerm n cs
    ∀ p ∈ allPositions cs, j + 1 < cs.length →
      cycleHead cs (j + 1) ≤ evalSigned σ (entryAt cs p).natAbs →
      entryAt res.1 p = entryAt cs p ∧ (entryAt cs p).natAbs ∉ sw
  /-- Swap property (IV) (`\label{sp:descents}`, `main.tex:522-528`): cumulative effect of swaps on
  `Des_Δ(π, σ) ∩ [n - 1]`. -/
  sp_descents :
    let z := cycleLast cs j
    let cs' := alg1While2 n π j n cs z.natAbs (z + ε).natAbs
    let σ := cycleDecompToSignedPerm n cs
    let σ' := cycleDecompToSignedPerm n cs'
    let d₁ := min z.natAbs (z + ε).natAbs
    let d₂ := min z.natAbs (z - ε).natAbs
    let d₃ := min (z + ε).natAbs (z + 2 * ε).natAbs
    d₁ ∉ desSymmDiff π σ' ∧
    (1 ≤ d₂ ∧ d₂ ≤ n - 1 → d₂ ∉ desSymmDiff π σ') ∧
    (1 ≤ d₃ ∧ d₃ ≤ n - 1 →
      (d₃ ∈ desSymmDiff π σ → d₃ ∉ desSymmDiff π σ') ∧
      (d₃ ∉ desSymmDiff π σ →
        evalSigned σ (z + ε).natAbs < evalSigned σ (z + 2 * ε).natAbs →
        d₃ ∉ desSymmDiff π σ')) ∧
    (∀ d, 1 ≤ d → d ≤ n - 1 → d ≠ d₃ → d ∉ desSymmDiff π σ → d ∉ desSymmDiff π σ')


end InvariantsAndInitialProperties

end Papers.arxiv_2508_02432

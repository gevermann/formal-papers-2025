module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Parvathi, A. Tamilselvi, D. Hepsi,
   "Study of $p$-Young tableaux, Robinson-Schensted correspondence and the lacunary Cauchy
   identity of group algebras $KG_{r}$ and $KSG_{r}$", arXiv:2507.00580,
   https://arxiv.org/abs/2507.00580. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_00580/README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMulWithZero
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Papers.arxiv_2507_00580.HookStrata

/-!
# Block Merging, Semistandard $p$-Young Tableaux, $p$-Contents, and $p$-Kostka Numbers

This module formalizes the combinatorial foundations of Section 4 (`Paper2rsl.tex`,
lines 646–757) of M. Parvathi, A. Tamilselvi, and D. Hepsi, *Study of $p$-Young tableaux,
Robinson-Schensted correspondence and the lacunary Cauchy identity of group algebras $KG_r$
and $KSG_r$* (`arXiv:2507.00580v1`):

- **Base and merged block decompositions (Lemma 4.1, Remark 5, Lemmas 4.6 & 4.7)**:
  unmerged block-size sequences $(p - 1, p - 2, p - 1, \dots, p - 1)$ and their $p$-power
  scalings, adjacent block merging along `Composition k`, the Type-1 / Type-2 decomposition into
  $2^{k - 2} + 2^{k - 2} = 2^{k - 1}$ merged block sequences, and the stratum counts $2^{2s - 1}$
  for $V^r_s$ and $2^{2s}$ for $W^r_s$.
- **Hook-block realization and Remark 5**: realization of hook partitions in
  $V^r_0, W^r_0, V^r_s, W^r_s$ by sequential `addHookBlock` additions of prescribed block sizes.
- **Semistandard $p$-Young tableaux ($\mathrm{SSYT}_p$), $p$-contents, and Frobenius monomial
  scaling (Definitions 4.2 & 4.3, Remark 4, Lemmas 4.4 & 4.5)**: `SSYTp`, `SSYTp.pContent`,
  content sets $\mathbb{Q}^{(r, s)}_{2s}$ and $\mathbb{Q}^{(r, s)}_{2s + 1}$, and the power
  identities $x^{p^{r - s}\alpha} = (x^\alpha)^{p^{r - s}}$ and
  $x^{p^{r - s - 1}\gamma} = (x^\gamma)^{p^{r - s - 1}}$ in `MvPowerSeries ℕ R`.
- **$p$-Kostka numbers and scale/leg invariance (Definition 4.8 & Lemma 4.9)**: fiber-cardinality
  $p$-Kostka numbers $K_{\lambda, \alpha}$ and their invariance under leg changes and $p$-power
  scaling.

## Source correspondence

- `Paper2rsl.tex`, lines 648–661 (Lemma 4.1 `\label{merging}`): `baseBlockSizes`,
  `mergedBlockSizes`, `type1MergedBlocks`, `type2MergedBlocks`,
  `mergedBlockSizes_eq_type1_or_type2`, `one_add_sum_Icc_pow_two`, `card_mergedBlockDiagrams`.
- `Paper2rsl.tex`, lines 662–693 (Definitions 4.2 & 4.3, Remark 4): `SSYTp`, `ssytpV0EquivNat`,
  `SSYTp.pContent`, `pTableauMonomial`, `pTableauMonomial_eq_prod`, `pContentSetVs`,
  `pContentSetWs`.
- `Paper2rsl.tex`, lines 694–705 (Remark 5 `\label{nob}`): `sum_scaledBaseBlockSizes_vs`,
  `sum_scaledBaseBlockSizes_ws`, `remark5_stratumVs_from_s_eq_one`.
- `Paper2rsl.tex`, lines 707–740 (Lemmas 4.4–4.7): `pTableauMonomial_scale_vs`,
  `pTableauMonomial_scale_ws`, `card_mergedBlockDiagrams_vs`, `card_mergedBlockDiagrams_ws`.
- `Paper2rsl.tex`, lines 742–756 (Definition 4.8 & Lemma 4.9 `\label{kostka}`): `pKostka`,
  `pKostkaVs`, `pKostkaWs`, `pKostkaVs_scale`, `pKostkaWs_scale`.
-/

public section

namespace Papers.arxiv_2507_00580

/-! ### Part 1: Unmerged Base Block Sizes and Remark 5 -/

/-- Unmerged base block-size sequence of length $k$: $[p - 1]$ for $k = 1$ (Remark 4), and
$(p - 1, p - 2, p - 1, \dots, p - 1)$ with $k - 2$ trailing copies of $p - 1$ for $k \ge 2$
(Lemma 4.1 & Remark 5). -/
def baseBlockSizes (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | 1 => [p - 1]
  | k + 2 => (p - 1) :: (p - 2) :: List.replicate k (p - 1)

@[simp] theorem baseBlockSizes_zero (p : ℕ) : baseBlockSizes p 0 = [] := by rfl
@[simp] theorem baseBlockSizes_one (p : ℕ) : baseBlockSizes p 1 = [p - 1] := by rfl

@[simp]
theorem baseBlockSizes_add_two (p m : ℕ) :
    baseBlockSizes p (m + 2) = (p - 1) :: (p - 2) :: List.replicate m (p - 1) := by rfl

/-- Scaled base block-size sequence obtained by multiplying every entry of `baseBlockSizes p k`
by $q$ (Remark 5 `\label{nob}`). -/
def scaledBaseBlockSizes (p q k : ℕ) : List ℕ :=
  (baseBlockSizes p k).map (q * ·)

theorem scaledBaseBlockSizes_def (p q k : ℕ) :
    scaledBaseBlockSizes p q k = (baseBlockSizes p k).map (q * ·) := by rfl

@[simp] theorem scaledBaseBlockSizes_one_scale (p k : ℕ) :
    scaledBaseBlockSizes p 1 k = baseBlockSizes p k := by simp [scaledBaseBlockSizes]

@[simp] theorem length_baseBlockSizes (p k : ℕ) : (baseBlockSizes p k).length = k := by
  rcases k with _ | _ | m <;> simp [baseBlockSizes]

@[simp] theorem length_scaledBaseBlockSizes (p q k : ℕ) :
    (scaledBaseBlockSizes p q k).length = k := by simp [scaledBaseBlockSizes]

private theorem list_sum_map_mul_left (q : ℕ) (l : List ℕ) :
    (l.map (q * ·)).sum = q * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

theorem sum_baseBlockSizes_of_two_le {p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k) :
    (baseBlockSizes p k).sum = k * p - (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : 1 ≤ p := by omega
  have h3 : (2 + m) + 1 ≤ (2 + m) * p := by nlinarith
  have hcomm : 2 + m = m + 2 := Nat.add_comm 2 m
  rw [hcomm, baseBlockSizes_add_two]
  simp only [List.sum_cons, List.sum_replicate, smul_eq_mul]
  rw [← hcomm]; zify [h1, hp, h3]; ring

theorem sum_scaledBaseBlockSizes (p q k : ℕ) :
    (scaledBaseBlockSizes p q k).sum = q * (baseBlockSizes p k).sum :=
  list_sum_map_mul_left q (baseBlockSizes p k)

/-- Sum of `scaledBaseBlockSizes` for $V^r_0$ and $W^r_0$ ($k = 1, q = p^{r - 1}$). -/
theorem sum_scaledBaseBlockSizes_v0 (p r : ℕ) :
    (scaledBaseBlockSizes p (p ^ (r - 1)) 1).sum = sizeV0 p r := by
  simp [scaledBaseBlockSizes, sizeV0_def, unitOrder_def]

/-- Remark 5.1: for $p \ge 2$ and $s \ge 1$, the $2s$ scaled base blocks for
$V^r_s$ sum to `sizeVs p r s`. -/
theorem sum_scaledBaseBlockSizes_vs {p r s : ℕ} (hp : 2 ≤ p) (hs : 1 ≤ s) :
    (scaledBaseBlockSizes p (p ^ (r - s)) (2 * s)).sum = sizeVs p r s := by
  rw [sum_scaledBaseBlockSizes, sum_baseBlockSizes_of_two_le hp (by omega), sizeVs_def]

/-- Remark 5.2: for $p \ge 2$ and $s \ge 1$, the $2s + 1$ scaled base blocks for
$W^r_s$ sum to `sizeWs p r s`. -/
theorem sum_scaledBaseBlockSizes_ws {p r s : ℕ} (hp : 2 ≤ p) (hs : 1 ≤ s) :
    (scaledBaseBlockSizes p (p ^ (r - s - 1)) (2 * s + 1)).sum = sizeWs p r s := by
  rw [sum_scaledBaseBlockSizes, sum_baseBlockSizes_of_two_le hp (by omega), sizeWs_def]
  congr 2

theorem pos_of_mem_scaledBaseBlockSizes {p q k x : ℕ} (hp : 3 ≤ p) (hq : 1 ≤ q)
    (hx : x ∈ scaledBaseBlockSizes p q k) : 0 < x := by
  rw [scaledBaseBlockSizes, List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩
  have hy_pos : 0 < y := by
    rcases k with _ | _ | m
    · simp [baseBlockSizes] at hy
    · simp [baseBlockSizes] at hy; omega
    · simp only [baseBlockSizes_add_two, List.mem_cons, List.mem_replicate] at hy
      rcases hy with rfl | rfl | ⟨_, rfl⟩ <;> omega
  exact Nat.mul_pos hq hy_pos

/-! ### Part 2: Adjacent Block Merging Along `Composition k` and Lemma 4.1 -/

/-- Merged block-size list obtained by grouping consecutive entries of `scaledBaseBlockSizes p q k`
according to `c : Composition k` and summing each merged group (Lemma 4.1). -/
def mergedBlockSizes (p q : ℕ) {k : ℕ} (c : Composition k) : List ℕ :=
  ((scaledBaseBlockSizes p q k).splitWrtComposition c).map List.sum

theorem mergedBlockSizes_def (p q : ℕ) {k : ℕ} (c : Composition k) :
    mergedBlockSizes p q c = ((scaledBaseBlockSizes p q k).splitWrtComposition c).map List.sum := by
  rfl

@[simp]
theorem length_mergedBlockSizes (p q : ℕ) {k : ℕ} (c : Composition k) :
    (mergedBlockSizes p q c).length = c.length := by simp [mergedBlockSizes]

/-- Indexed access to the $t$-th merged block size of `c : Composition k`. -/
def mergedBlockSizeFun (p q : ℕ) {k : ℕ} (c : Composition k) (t : Fin c.length) : ℕ :=
  (mergedBlockSizes p q c)[t.1]'(by rw [length_mergedBlockSizes]; exact t.2)

theorem mergedBlockSizeFun_def (p q : ℕ) {k : ℕ} (c : Composition k) (t : Fin c.length) :
    mergedBlockSizeFun p q c t =
      (mergedBlockSizes p q c)[t.1]'(by rw [length_mergedBlockSizes]; exact t.2) := by rfl

theorem ofFn_mergedBlockSizeFun (p q : ℕ) {k : ℕ} (c : Composition k) :
    List.ofFn (mergedBlockSizeFun p q c) = mergedBlockSizes p q c := by
  apply List.ext_getElem
  · simp
  · intro i _ _; simp [mergedBlockSizeFun]

private theorem list_take_map {α β : Type*} (f : α → β) :
    ∀ (n : ℕ) (l : List α), List.take n (l.map f) = (List.take n l).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (f x :: ·) (list_take_map f n xs)

private theorem list_drop_map {α β : Type*} (f : α → β) :
    ∀ (n : ℕ) (l : List α), List.drop n (l.map f) = (List.drop n l).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: xs => list_drop_map f n xs

private theorem splitWrtCompositionAux_map {α β : Type*} (f : α → β) :
    ∀ (l : List α) (ns : List ℕ),
      (l.map f).splitWrtCompositionAux ns = (l.splitWrtCompositionAux ns).map (List.map f)
  | _, [] => rfl
  | l, n :: ns => by
      simp only [List.splitWrtCompositionAux, List.splitAt_eq, list_take_map, list_drop_map,
        List.map_cons]
      rw [splitWrtCompositionAux_map f (l.drop n) ns]

/-- Scaling the base blocks by $q$ scales every merged block size by $q$. -/
theorem mergedBlockSizes_scale (p q : ℕ) {k : ℕ} (c : Composition k) :
    mergedBlockSizes p q c = (mergedBlockSizes p 1 c).map (q * ·) := by
  rw [mergedBlockSizes_def, mergedBlockSizes_def, scaledBaseBlockSizes_one_scale,
    scaledBaseBlockSizes_def, List.splitWrtComposition, List.splitWrtComposition,
    splitWrtCompositionAux_map, List.map_map, List.map_map]
  congr 1
  funext sub
  exact list_sum_map_mul_left q sub

theorem mergedBlockSizeFun_scale (p q : ℕ) {k : ℕ} (c : Composition k) (t : Fin c.length) :
    mergedBlockSizeFun p q c t = q * mergedBlockSizeFun p 1 c t := by
  rw [mergedBlockSizeFun_def, mergedBlockSizeFun_def]
  have h := congrArg (fun l : List ℕ ↦ l[t.1]?) (mergedBlockSizes_scale p q c)
  have ht₁ : t.1 < (mergedBlockSizes p q c).length := by rw [length_mergedBlockSizes]; exact t.2
  have ht₂ : t.1 < ((mergedBlockSizes p 1 c).map (q * ·)).length := by simp [t.2]
  rw [List.getElem?_eq_getElem ht₁, List.getElem?_eq_getElem ht₂, List.getElem_map] at h
  exact Option.some.inj h

private theorem sum_map_sum_splitWrtCompositionAux :
    ∀ (ns : List ℕ) (l : List ℕ), ns.sum = l.length →
      ((l.splitWrtCompositionAux ns).map List.sum).sum = l.sum
  | [], l, h => by have hl := List.length_eq_zero_iff.mp h.symm; subst hl; rfl
  | n :: ns, l, h => by
      rw [List.sum_cons] at h
      have hdrop : ns.sum = (l.drop n).length := by
        rw [List.length_drop, ← h, Nat.add_sub_cancel_left]
      simp only [List.splitWrtCompositionAux, List.splitAt_eq, List.map_cons, List.sum_cons]
      rw [sum_map_sum_splitWrtCompositionAux ns (l.drop n) hdrop, ← List.sum_append,
        List.take_append_drop]

/-- Merging blocks preserves the total number of boxes. -/
@[simp]
theorem sum_mergedBlockSizes (p q : ℕ) {k : ℕ} (c : Composition k) :
    (mergedBlockSizes p q c).sum = (scaledBaseBlockSizes p q k).sum :=
  sum_map_sum_splitWrtCompositionAux c.blocks _ (c.blocks_sum.trans
    (length_scaledBaseBlockSizes p q k).symm)

/-- For $p \ge 3$ and $q \ge 1$, every merged block has strictly positive size. -/
theorem pos_of_mem_mergedBlockSizes {p q k : ℕ} (hp : 3 ≤ p) (hq : 1 ≤ q)
    (c : Composition k) {s : ℕ} (hs : s ∈ mergedBlockSizes p q c) : 0 < s := by
  rw [mergedBlockSizes_def, List.mem_map] at hs
  rcases hs with ⟨sub, hsub, rfl⟩
  let c' : Composition (scaledBaseBlockSizes p q k).length :=
    c.cast (length_scaledBaseBlockSizes p q k).symm
  have hsub' : sub ∈ (scaledBaseBlockSizes p q k).splitWrtComposition c' := hsub
  have hlen : 0 < sub.length := List.length_pos_of_mem_splitWrtComposition hsub'
  rcases sub with _ | ⟨x, xs⟩
  · simp at hlen
  · have hx_mem : x ∈ scaledBaseBlockSizes p q k := by
      have h1 : x ∈ ((scaledBaseBlockSizes p q k).splitWrtComposition c').flatten :=
        List.mem_flatten.mpr ⟨x :: xs, hsub', List.mem_cons_self⟩
      rwa [List.flatten_splitWrtComposition] at h1
    have hx_pos := pos_of_mem_scaledBaseBlockSizes hp hq hx_mem
    simp only [List.sum_cons]; omega

theorem mergedBlockSizeFun_pos {p q k : ℕ} (hp : 3 ≤ p) (hq : 1 ≤ q)
    (c : Composition k) (t : Fin c.length) : 0 < mergedBlockSizeFun p q c t :=
  pos_of_mem_mergedBlockSizes hp hq c (List.getElem_mem _)

private theorem sum_add_defect_eq_length_mul {m : ℕ} :
    ∀ {S : List ℕ}, (∀ x ∈ S, x ≤ m) →
      S.sum + (S.map (fun x ↦ m - x)).sum = S.length * m
  | [], _ => by simp
  | x :: xs, h => by
      have hx : x ≤ m := h x List.mem_cons_self
      have ih := sum_add_defect_eq_length_mul (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
      simp only [List.sum_cons, List.map_cons, List.length_cons]
      zify [hx]; linarith

private theorem sum_le_sum_flatten_of_mem {L : List (List ℕ)} {S : List ℕ} (hS : S ∈ L) :
    S.sum ≤ L.flatten.sum := by
  induction L with
  | nil => simp at hS
  | cons hd tl ih =>
      simp only [List.flatten_cons, List.sum_append]
      rcases List.mem_cons.mp hS with rfl | hmem
      · omega
      · have := ih hmem; omega

/-- Left-inverse recovery of `c.blocks` from `mergedBlockSizes p q c` when $p \ge 3$ and
$q \ge 1$: adding $q$ and dividing by $q(p - 1)$ recovers every part of `c`. -/
theorem map_div_mergedBlockSizes {p q k : ℕ} (hp : 3 ≤ p) (hq : 1 ≤ q) (c : Composition k) :
    (mergedBlockSizes p q c).map (fun s ↦ (s + q) / (q * (p - 1))) = c.blocks := by
  have h1 : (mergedBlockSizes p q c).map (fun s ↦ (s + q) / (q * (p - 1))) =
      (mergedBlockSizes p 1 c).map (fun s ↦ (s + 1) / (p - 1)) := by
    rw [mergedBlockSizes_scale, List.map_map]
    congr 1; funext s; dsimp
    have hmul : q * s + q = q * (s + 1) := by ring
    rw [hmul, Nat.mul_div_mul_left _ _ hq]
  rw [h1]
  let c' : Composition (baseBlockSizes p k).length :=
    c.cast (length_baseBlockSizes p k).symm
  have hle_all : ∀ x ∈ baseBlockSizes p k, x ≤ p - 1 := by
    intro x hx
    rcases k with _ | _ | m
    · simp [baseBlockSizes] at hx
    · simp [baseBlockSizes] at hx; omega
    · simp only [baseBlockSizes_add_two, List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | rfl | ⟨_, rfl⟩ <;> omega
  have hdef_le : ((baseBlockSizes p k).map (fun x ↦ (p - 1) - x)).sum ≤ 1 := by
    rcases k with _ | _ | m
    · exact Nat.zero_le 1
    · simp [baseBlockSizes]
    · simp only [baseBlockSizes_add_two, List.map_cons, List.map_replicate, tsub_self,
        List.sum_cons, List.sum_replicate, smul_zero, add_zero]; omega
  have hsub_eq : ∀ S ∈ (baseBlockSizes p k).splitWrtComposition c',
      (S.sum + 1) / (p - 1) = S.length := by
    intro S hS
    have hflat_eq : ((baseBlockSizes p k).splitWrtComposition c').flatten = baseBlockSizes p k :=
      List.flatten_splitWrtComposition (baseBlockSizes p k) c'
    have hS_le : ∀ x ∈ S, x ≤ p - 1 := fun x hx ↦
      hle_all x (hflat_eq ▸ List.mem_flatten.mpr ⟨S, hS, hx⟩)
    have hS_def : (S.map (fun x ↦ (p - 1) - x)).sum ≤ 1 := by
      have hmem_map : S.map (fun x ↦ (p - 1) - x) ∈
          ((baseBlockSizes p k).splitWrtComposition c').map (List.map (fun x ↦ (p - 1) - x)) :=
        List.mem_map_of_mem hS
      have hle1 := sum_le_sum_flatten_of_mem hmem_map
      rw [← List.map_flatten, hflat_eq] at hle1
      exact hle1.trans hdef_le
    have hsum_eq := sum_add_defect_eq_length_mul hS_le
    have hp1_pos : 0 < p - 1 := by omega
    have hp1_gt : 1 < p - 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS_def with hd0 | hd1
    · rw [hd0, add_zero] at hsum_eq
      rw [hsum_eq, add_comm, Nat.add_mul_div_right _ _ hp1_pos, Nat.div_eq_of_lt hp1_gt, zero_add]
    · rw [hd1] at hsum_eq
      rw [hsum_eq, Nat.mul_div_cancel _ hp1_pos]
  calc
    (mergedBlockSizes p 1 c).map (fun s ↦ (s + 1) / (p - 1))
      = ((baseBlockSizes p k).splitWrtComposition c').map (fun S ↦ (S.sum + 1) / (p - 1)) := by
          simp [mergedBlockSizes_def, List.splitWrtComposition, c']
    _ = ((baseBlockSizes p k).splitWrtComposition c').map List.length :=
          List.map_congr_left hsub_eq
    _ = c'.blocks := List.map_length_splitWrtComposition (baseBlockSizes p k) c'
    _ = c.blocks := rfl

/-- Injectivity of `mergedBlockSizes p q` on `Composition k` for $p \ge 3$ and $q \ge 1$. -/
theorem mergedBlockSizes_injective {p q k : ℕ} (hp : 3 ≤ p) (hq : 1 ≤ q) :
    Function.Injective (mergedBlockSizes p q (k := k)) := by
  intro c₁ c₂ h
  ext1
  rw [← map_div_mergedBlockSizes hp hq c₁, ← map_div_mergedBlockSizes hp hq c₂, h]

/-- Type-1 merged block-size list from the proof of Lemma 4.1 (`Paper2rsl.tex`, lines 654, 663). -/
def type1MergedBlocks (p q k : ℕ) {l : ℕ} (a : Composition l) : List ℕ :=
  (q * (p * (k - l) - (k + 1 - l))) :: a.blocks.map (fun ai ↦ ai * q * (p - 1))

/-- Type-2 merged block-size list from the proof of Lemma 4.1 (`Paper2rsl.tex`, lines 657, 663). -/
def type2MergedBlocks (p q k : ℕ) {l : ℕ} (a : Composition l) : List ℕ :=
  (q * (p - 1)) :: (q * (p * (k - 1 - l) - (k - l))) :: a.blocks.map (fun ai ↦ ai * q * (p - 1))

private theorem splitWrtCompositionAux_replicate (c : ℕ) :
    ∀ (ns : List ℕ) (m : ℕ), ns.sum = m →
      ((List.replicate m c).splitWrtCompositionAux ns).map List.sum =
        ns.map (fun ai ↦ ai * c)
  | [], _, _ => rfl
  | n :: ns, m, h => by
      rw [List.sum_cons] at h
      have hn : n ≤ m := by omega
      simp only [List.splitWrtCompositionAux, List.splitAt_eq, List.take_replicate,
        Nat.min_eq_left hn, List.drop_replicate, List.map_cons, List.sum_replicate, smul_eq_mul]
      congr 1
      exact splitWrtCompositionAux_replicate c ns (m - n) (by omega)

/-- Explicit Type-1 / Type-2 classification of `mergedBlockSizes` matching the proof of Lemma 4.1
(`Paper2rsl.tex`, lines 654–659) and Definition 4.2 (`lines 663–666`). -/
theorem mergedBlockSizes_eq_type1_or_type2 {p q k : ℕ} (hp : 3 ≤ p) (hk : 2 ≤ k)
    (c : Composition k) :
    (∃ (l : ℕ) (_ : l ≤ k - 2) (a : Composition l),
      c.blocks = (k - l) :: a.blocks ∧ mergedBlockSizes p q c = type1MergedBlocks p q k a) ∨
    (∃ (l : ℕ) (_ : l ≤ k - 2) (a : Composition l),
      c.blocks = 1 :: (k - 1 - l) :: a.blocks ∧
        mergedBlockSizes p q c = type2MergedBlocks p q k a) := by
  have hk_eq : k = (k - 2) + 2 := by omega
  let m := k - 2
  have hbase : baseBlockSizes p k = (p - 1) :: (p - 2) :: List.replicate m (p - 1) := by
    conv_lhs => rw [hk_eq]
    rfl
  rcases hblocks : c.blocks with _ | ⟨b₀, bs⟩
  · have hsum := c.blocks_sum; rw [hblocks] at hsum; simp at hsum; omega
  · have hb₀ : 1 ≤ b₀ := c.one_le_blocks (by simp [hblocks])
    have hsum0 : b₀ + bs.sum = k := by simpa [hblocks] using c.blocks_sum
    rcases Nat.eq_or_lt_of_le hb₀ with hb₀_eq | hb₀_gt
    · right
      subst hb₀_eq
      rcases bs with _ | ⟨b₁, bs'⟩
      · simp at hsum0; omega
      · have hb₁ : 1 ≤ b₁ := c.one_le_blocks (by simp [hblocks])
        have hsum1 : 1 + b₁ + bs'.sum = k := by simpa [Nat.add_assoc] using hsum0
        let l := bs'.sum
        let a : Composition l := ⟨bs', fun hx ↦ c.blocks_pos (by simp [hblocks, hx]), rfl⟩
        have hb₁_eq : b₁ = k - 1 - l := by omega
        refine ⟨l, by omega, a, by simp [a, hb₁_eq], ?_⟩
        rw [mergedBlockSizes_scale, mergedBlockSizes_def, scaledBaseBlockSizes_one_scale,
          List.splitWrtComposition, hblocks, hbase]
        rcases b₁ with _ | b₁'
        · omega
        · have hb₁'_le : b₁' ≤ m := by omega
          simp only [List.splitWrtCompositionAux, List.splitAt_eq, List.take_succ_cons,
            List.take_zero, List.drop_succ_cons, List.drop_zero, List.take_replicate,
            Nat.min_eq_left hb₁'_le, List.drop_replicate, List.map_cons, List.sum_cons,
            List.sum_nil, add_zero, List.sum_replicate, smul_eq_mul]
          rw [splitWrtCompositionAux_replicate (p - 1) bs' (m - b₁') (by omega)]
          simp only [type2MergedBlocks, a, List.map_map, List.cons.injEq]
          refine ⟨trivial, ?_, ?_⟩
          · congr 1
            have hb₁'_eq : k - 1 - l = b₁' + 1 := by omega
            have hkl_eq : k - l = b₁' + 2 := by omega
            rw [hb₁'_eq, hkl_eq]
            have h1 : 1 ≤ p := by omega
            have h2 : 2 ≤ p := by omega
            have h3 : b₁' + 2 ≤ p * (b₁' + 1) := by nlinarith
            zify [h1, h2, h3]; ring
          · congr 1; funext ai; dsimp; ring
    · left
      let l := bs.sum
      let a : Composition l := ⟨bs, fun hx ↦ c.blocks_pos (by simp [hblocks, hx]), rfl⟩
      have hb₀_eq2 : b₀ = k - l := by omega
      refine ⟨l, by omega, a, by simp [a, hb₀_eq2], ?_⟩
      rw [mergedBlockSizes_scale, mergedBlockSizes_def, scaledBaseBlockSizes_one_scale,
        List.splitWrtComposition, hblocks, hbase]
      obtain ⟨b₀', rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ b₀ by omega)
      rw [Nat.add_comm 2 b₀']
      have hb₀'_le : b₀' ≤ m := by omega
      simp only [List.splitWrtCompositionAux, List.splitAt_eq, List.take_succ_cons,
        List.drop_succ_cons, List.take_replicate, Nat.min_eq_left hb₀'_le, List.drop_replicate,
        List.map_cons, List.sum_cons, List.sum_replicate, smul_eq_mul]
      rw [splitWrtCompositionAux_replicate (p - 1) bs (m - b₀') (by omega)]
      simp only [type1MergedBlocks, a, List.map_map, List.cons.injEq]
      refine ⟨?_, ?_⟩
      · congr 1
        have hb₀'_eq : k - l = b₀' + 2 := by omega
        have hkl_eq : k + 1 - l = b₀' + 3 := by omega
        rw [hb₀'_eq, hkl_eq]
        have h1 : 1 ≤ p := by omega
        have h2 : 2 ≤ p := by omega
        have h3 : b₀' + 3 ≤ p * (b₀' + 2) := by nlinarith
        zify [h1, h2, h3]; ring
      · congr 1; funext ai; dsimp; ring

/-- Counting identity $1 + \sum_{l = 1}^{k - 2} 2^{l - 1} = 2^{k - 2}$ used twice in the proof of
Lemma 4.1 (`Paper2rsl.tex`, lines 654 & 657). -/
theorem one_add_sum_Icc_pow_two (k : ℕ) :
    1 + ∑ l ∈ Finset.Icc 1 (k - 2), 2 ^ (l - 1) = 2 ^ (k - 2) := by
  suffices ∀ m : ℕ, 1 + ∑ l ∈ Finset.Icc 1 m, 2 ^ (l - 1) = 2 ^ m from this (k - 2)
  intro m
  induction m with
  | zero => simp
  | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel]
      calc
        1 + (2 ^ n + ∑ x ∈ Finset.Icc 1 n, 2 ^ (x - 1))
          = 2 ^ n + (1 + ∑ x ∈ Finset.Icc 1 n, 2 ^ (x - 1)) := by ring
        _ = 2 ^ n + 2 ^ n := by rw [ih]
        _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- Finite set of all merged $p$-Young diagram block-size sequences for parameters $(p, q, k)$. -/
def mergedBlockDiagramFinset (p q k : ℕ) : Finset (List ℕ) :=
  Finset.univ.image (mergedBlockSizes p q (k := k))

/-- **Lemma 4.1 (`\label{merging}`, `Paper2rsl.tex`, lines 648–661)**: for $p \ge 3$, $q \ge 1$,
the total number of merged $p$-Young diagram block-size sequences from $k$ blocks is $2^{k - 1}$. -/
theorem card_mergedBlockDiagrams {p q k : ℕ} (hp : 3 ≤ p) (hq : 1 ≤ q) :
    (mergedBlockDiagramFinset p q k).card = 2 ^ (k - 1) := by
  rw [mergedBlockDiagramFinset, Finset.card_image_of_injective _ (mergedBlockSizes_injective hp hq),
    Finset.card_univ, composition_card]

/-- **Lemma 4.6 (`Paper2rsl.tex`, lines 728–733)**: for $p \ge 3$ and $1 \le s \le r$, the number
of merged block-size sequences for $\lambda(p^{r - s}[2sp - (2s + 1)], k) \in V^r_s$ ($2s$ blocks)
is $2^{2s - 1}$. -/
theorem card_mergedBlockDiagrams_vs {p r s : ℕ} (hp : 3 ≤ p) :
    (mergedBlockDiagramFinset p (p ^ (r - s)) (2 * s)).card = 2 ^ (2 * s - 1) :=
  card_mergedBlockDiagrams hp (Nat.one_le_pow _ _ (by omega))

/-- **Lemma 4.7 (`Paper2rsl.tex`, lines 735–740)**: for $p \ge 3$, $1 \le s$, and $s + 1 \le r$,
the number of merged block-size sequences for
$\lambda(p^{r - s - 1}[(2s + 1)p - 2(s + 1)], k) \in W^r_s$ ($2s + 1$ blocks) is $2^{2s}$. -/
theorem card_mergedBlockDiagrams_ws {p r s : ℕ} (hp : 3 ≤ p) :
    (mergedBlockDiagramFinset p (p ^ (r - s - 1)) (2 * s + 1)).card = 2 ^ (2 * s) := by
  simpa using card_mergedBlockDiagrams (k := 2 * s + 1) hp (Nat.one_le_pow _ _ (by omega))

/-! ### Part 3: Concrete Hook-Block Realization and Remark 5.3 -/

/-- A block-size sequence `sizes` realizes a Young diagram `μ` when every block size is strictly
positive and `μ` is obtained from an initial hook diagram `hookDiagram b₀ i₀` ($i_0 < b_0$) by
sequential `addHookBlock` additions of `HookBlock`s whose sizes match `sizes.tail`. -/
def RealizesHookShape (sizes : List ℕ) (μ : YoungDiagram) : Prop :=
  (∀ s ∈ sizes, 0 < s) ∧
  ∃ (b₀ i₀ : ℕ) (bs : List HookBlock),
    i₀ < b₀ ∧ sizes = b₀ :: bs.map HookBlock.size ∧ bs.foldl addHookBlock (hookDiagram b₀ i₀) = μ

private theorem hookBlock_size_eq (B : HookBlock) : B.size = B.horiz + B.vert := by
  rcases B with ⟨m, n⟩; exact HookBlock.size_mk m n

private theorem foldl_addHookBlock_hookDiagram :
    ∀ (bs : List HookBlock) (k i : ℕ), i < k →
      bs.foldl addHookBlock (hookDiagram k i) =
        hookDiagram (k + (bs.map HookBlock.size).sum) (i + (bs.map HookBlock.vert).sum)
  | [], _, _, _ => by simp
  | B :: bs, k, i, hi => by
      simp only [List.foldl_cons, addHookBlock_hookDiagram hi, List.map_cons, List.sum_cons,
        hookBlock_size_eq B]
      rw [foldl_addHookBlock_hookDiagram bs (k + B.horiz + B.vert) (i + B.vert) (by omega)]
      have h1 : k + B.horiz + B.vert + (bs.map HookBlock.size).sum =
          k + (B.horiz + B.vert + (bs.map HookBlock.size).sum) := by omega
      have h2 : i + B.vert + (bs.map HookBlock.vert).sum =
          i + (B.vert + (bs.map HookBlock.vert).sum) := by omega
      rw [h1, h2]

private theorem list_vert_sum_le_size_sum :
    ∀ (bs : List HookBlock), (bs.map HookBlock.vert).sum ≤ (bs.map HookBlock.size).sum
  | [] => le_rfl
  | B :: bs => by
      simp only [List.map_cons, List.sum_cons, hookBlock_size_eq B]
      have := list_vert_sum_le_size_sum bs; omega

private theorem exists_hookBlocks_of_vert_le :
    ∀ (rest : List ℕ) (v : ℕ), v ≤ rest.sum →
      ∃ bs : List HookBlock, bs.map HookBlock.size = rest ∧ (bs.map HookBlock.vert).sum = v
  | [], v, hv => by have hv0 : v = 0 := (by simpa using hv); subst hv0; exact ⟨[], rfl, rfl⟩
  | s :: rest, v, hv => by
      simp only [List.sum_cons] at hv
      let v₀ := min v s
      obtain ⟨bs, hsz, hvt⟩ := exists_hookBlocks_of_vert_le rest (v - v₀) (by omega)
      refine ⟨⟨s - v₀, v₀⟩ :: bs, ?_, ?_⟩
      · simp only [List.map_cons, HookBlock.size_mk, hsz]; congr 1; omega
      · simp only [List.map_cons, List.sum_cons, hvt]; omega

/-- Exact characterization of `RealizesHookShape` on hook Young diagrams `hookDiagram N i`
($i < N$): a nonempty positive block-size sequence realizes `hookDiagram N i` if and only if its
sum equals $N$. -/
theorem realizesHookShape_hookDiagram_iff {sizes : List ℕ} {N i : ℕ} (hi : i < N) :
    RealizesHookShape sizes (hookDiagram N i) ↔
      sizes ≠ [] ∧ (∀ s ∈ sizes, 0 < s) ∧ sizes.sum = N := by
  constructor
  · rintro ⟨hpos, b₀, i₀, bs, hi₀, rfl, hfold⟩
    rw [foldl_addHookBlock_hookDiagram bs b₀ i₀ hi₀] at hfold
    have hlt : i₀ + (bs.map HookBlock.vert).sum < b₀ + (bs.map HookBlock.size).sum := by
      have := list_vert_sum_le_size_sum bs; omega
    have heq := (hookDiagram_eq_iff hlt hi).mp hfold
    exact ⟨List.cons_ne_nil _ _, hpos, by simpa using heq.1⟩
  · rintro ⟨hne, hpos, hsum⟩
    rcases sizes with _ | ⟨b₀, rest⟩
    · exact False.elim (hne rfl)
    · have hb₀ : 0 < b₀ := hpos b₀ List.mem_cons_self
      let i₀ := min i (b₀ - 1)
      have hi₀ : i₀ < b₀ := by omega
      have hv_le : i - i₀ ≤ rest.sum := by simp only [List.sum_cons] at hsum; omega
      obtain ⟨bs, hsz, hvt⟩ := exists_hookBlocks_of_vert_le rest (i - i₀) hv_le
      refine ⟨hpos, b₀, i₀, bs, hi₀, by rw [hsz], ?_⟩
      rw [foldl_addHookBlock_hookDiagram bs b₀ i₀ hi₀, hsz, hvt]
      have hN : b₀ + rest.sum = N := by simpa using hsum
      have hi_eq : i₀ + (i - i₀) = i := by omega
      rw [hN, hi_eq]

/-- Every merged block decomposition `c : Composition k` ($k \ge 1$, $p \ge 3$, $q \ge 1$)
realizes every valid hook diagram of size `(scaledBaseBlockSizes p q k).sum`. -/
theorem realizesHookShape_mergedBlockSizes {p q k i : ℕ} (hp : 3 ≤ p) (hq : 1 ≤ q) (hk : 1 ≤ k)
    (c : Composition k) (hi : i < (scaledBaseBlockSizes p q k).sum) :
    RealizesHookShape (mergedBlockSizes p q c)
      (hookDiagram (scaledBaseBlockSizes p q k).sum i) := by
  rw [realizesHookShape_hookDiagram_iff hi]
  refine ⟨?_, fun s hs ↦ pos_of_mem_mergedBlockSizes hp hq c hs, sum_mergedBlockSizes p q c⟩
  intro hnil
  have hlen := congrArg List.length hnil
  rw [length_mergedBlockSizes] at hlen
  have hk0 : k = 0 := c.length_eq_zero.mp hlen
  omega

/-- Every merged block decomposition `c : Composition (2 * s)` realizes every $\mu \in V^r_s$. -/
theorem realizesHookShape_of_mem_stratumVs {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s)
    {μ : YoungDiagram} (hμ : μ ∈ stratumVs p r s) (c : Composition (2 * s)) :
    RealizesHookShape (mergedBlockSizes p (p ^ (r - s)) c) μ := by
  rcases mem_stratumVs_iff.mp hμ with ⟨i, ⟨_, hi_max⟩, rfl⟩
  have hi : i < sizeVs p r s := lt_of_lt_of_le hi_max (legMaxVs_le_sizeVs hp hs)
  have hsum := sum_scaledBaseBlockSizes_vs (r := r) (by omega : 2 ≤ p) hs
  rw [← hsum] at hi ⊢
  exact realizesHookShape_mergedBlockSizes hp (Nat.one_le_pow _ _ (by omega)) (by omega) c hi

/-- Every `c : Composition (2 * s + 1)` realizes every $\mu \in W^r_s$. -/
theorem realizesHookShape_of_mem_stratumWs {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s)
    {μ : YoungDiagram} (hμ : μ ∈ stratumWs p r s) (c : Composition (2 * s + 1)) :
    RealizesHookShape (mergedBlockSizes p (p ^ (r - s - 1)) c) μ := by
  rcases mem_stratumWs_iff.mp hμ with ⟨i, ⟨_, hi_max⟩, rfl⟩
  have hi : i < sizeWs p r s := lt_of_lt_of_le hi_max (legMaxWs_le_sizeWs hp hs)
  have hsum := sum_scaledBaseBlockSizes_ws (r := r) (by omega : 2 ≤ p) hs
  rw [← hsum] at hi ⊢
  exact realizesHookShape_mergedBlockSizes hp (Nat.one_le_pow _ _ (by omega)) (by omega) c hi

/-- Remark 5.3 (`Paper2rsl.tex`, lines 701–704): every hook diagram $\mu \in V^r_s$ is obtained
from some $\mu_1 \in V^{r - s + 1}_1$ by adding $2(s - 1)$ blocks of size $p^{r - s}(p - 1)$, and
$\mu_1$ is obtained from some $\mu_0 \in V^{r - s + 1}_0$ by adding a $p^{r - s}(p - 2)$ block. -/
theorem remark5_stratumVs_from_s_eq_one {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s)
    {μ : YoungDiagram} (hμ : μ ∈ stratumVs p r s) :
    ∃ μ₀ ∈ stratumV0 p (r - s + 1), ∃ B₀ : HookBlock, ∃ bs : List HookBlock,
      B₀.size = p ^ (r - s) * (p - 2) ∧
      addHookBlock μ₀ B₀ ∈ stratumVs p (r - s + 1) 1 ∧
      bs.length = 2 * (s - 1) ∧
      (∀ B ∈ bs, B.size = p ^ (r - s) * (p - 1)) ∧
      bs.foldl addHookBlock (addHookBlock μ₀ B₀) = μ := by
  rcases mem_stratumVs_iff.mp hμ with ⟨k, ⟨hk_min, hk_max⟩, rfl⟩
  let q := p ^ (r - s)
  let u := k - legMinVs p r s
  have hu_lt : u < q := by
    have := legMinVs_add_pow_eq_legMaxVs (r := r) hp hs; omega
  let k' := q * (p - 2) + u
  have hk'_lt0 : k' < sizeV0 p (r - s + 1) := by
    rw [sizeV0_def, unitOrder_def, Nat.add_sub_cancel]
    have h1 : p - 2 + 1 = p - 1 := by omega
    calc
      q * (p - 2) + u < q * (p - 2) + q := by omega
      _ = q * (p - 2 + 1) := by ring
      _ = q * (p - 1) := by rw [h1]
  let μ₀ := hookDiagram (sizeV0 p (r - s + 1)) k'
  have hμ₀ : μ₀ ∈ stratumV0 p (r - s + 1) := mem_stratumV0_iff.mpr ⟨k', hk'_lt0, rfl⟩
  let B₀ : HookBlock := ⟨q * (p - 2), 0⟩
  have hB₀_eq : addHookBlock μ₀ B₀ = hookDiagram (sizeVs p (r - s + 1) 1) k' := by
    dsimp [μ₀, B₀]
    rw [addHookBlock_hookDiagram hk'_lt0]
    dsimp
    have hN : sizeV0 p (r - s + 1) + q * (p - 2) = sizeVs p (r - s + 1) 1 := by
      rw [sizeV0_def, unitOrder_def, sizeVs_def, Nat.add_sub_cancel]
      have hp1 : 1 ≤ p := by omega
      have hp2 : 2 ≤ p := by omega
      have hp3 : 3 ≤ 2 * 1 * p := by omega
      dsimp [q]; zify [hp1, hp2, hp3]; ring
    rw [hN]
  have hμ₁ : addHookBlock μ₀ B₀ ∈ stratumVs p (r - s + 1) 1 := by
    rw [hB₀_eq, mem_stratumVs_iff]
    refine ⟨k', ⟨?_, ?_⟩, rfl⟩
    · rw [legMinVs_def, Nat.add_sub_cancel]
      have hsub : 1 * p - (1 + 1) = p - 2 := by omega
      rw [hsub]; dsimp [k', q]; omega
    · rw [legMaxVs_def, Nat.add_sub_cancel]
      simpa [sizeV0_def, unitOrder_def, q] using hk'_lt0
  let bs : List HookBlock :=
    List.replicate (s - 1) ⟨0, q * (p - 1)⟩ ++ List.replicate (s - 1) ⟨q * (p - 1), 0⟩
  refine ⟨μ₀, hμ₀, B₀, bs, ?_, hμ₁, by simp [bs]; omega, ?_, ?_⟩
  · simp [B₀, HookBlock.size_mk, q]
  · intro B hB
    simp only [bs, List.mem_append, List.mem_replicate] at hB
    rcases hB with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [HookBlock.size_mk, q]
  · have hk'_lt1 : k' < sizeVs p (r - s + 1) 1 := by
      have hle := legMaxVs_le_sizeVs (p := p) (r := r - s + 1) (s := 1) hp le_rfl
      have hmax : legMaxVs p (r - s + 1) 1 = sizeV0 p (r - s + 1) := by
        simp [legMaxVs_def, sizeV0_def, unitOrder_def]
      omega
    rw [hB₀_eq, foldl_addHookBlock_hookDiagram bs _ _ hk'_lt1]
    have hN : sizeVs p (r - s + 1) 1 + (bs.map HookBlock.size).sum = sizeVs p r s := by
      simp only [bs, List.map_append, List.map_replicate, HookBlock.size_mk, zero_add, add_zero,
        List.sum_append, List.sum_replicate, smul_eq_mul]
      rw [sizeVs_def, sizeVs_def, Nat.add_sub_cancel]
      have hp1 : 1 ≤ p := by omega
      have h3a : 3 ≤ 2 * 1 * p := by omega
      have h3b : 2 * s + 1 ≤ 2 * s * p := by nlinarith
      dsimp [q]; zify [hs, hp1, h3a, h3b]; ring
    have hk_eq : k' + (bs.map HookBlock.vert).sum = k := by
      simp only [bs, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
        smul_eq_mul, mul_zero, add_zero]
      have hleg : legMinVs p r s = q * (p - 2) + (s - 1) * (q * (p - 1)) := by
        rw [legMinVs_def]
        have hp1 : 1 ≤ p := by omega
        have hp2 : 2 ≤ p := by omega
        have hsp : s + 1 ≤ s * p := by nlinarith
        dsimp [q]; zify [hs, hp1, hp2, hsp]; ring
      dsimp [k', u]; omega
    rw [hN, hk_eq]

/-! ### Part 4: Semistandard $p$-Young Tableaux ($\mathrm{SSYT}_p$) and $p$-Contents -/

/-- A semistandard $p$-Young tableau (`SSYTp`, Definition 4.2 & Remark 4) of hook shape
`μ : YoungDiagram` at parameters $(p, q, k)$ consists of a merged block decomposition
`comp : Composition k`, a strictly increasing sequence of variable indices
`entries : Fin comp.length ↪o ℕ` filling the merged blocks, and a witness that `μ` is realized
by hook-block additions of those merged block sizes. -/
@[ext]
structure SSYTp (p q k : ℕ) (μ : YoungDiagram) where
  /-- Composition grouping the $k$ unmerged base blocks into merged blocks. -/
  comp : Composition k
  /-- Strictly increasing variable indices $(j_1 < j_2 < \dots < j_m)$ filling the merged blocks. -/
  entries : Fin comp.length ↪o ℕ
  /-- Hook-block realization witness for the diagram `μ`. -/
  realizes : RealizesHookShape (mergedBlockSizes p q comp) μ

/-- Canonical equivalence between `SSYTp p q k μ` and pairs
`(c : Composition k) × (Fin c.length ↪o ℕ)` whenever every merged block sequence realizes `μ`. -/
def ssytpEquivSigma {p q k : ℕ} {μ : YoungDiagram}
    (hreal : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p q c) μ) :
    SSYTp p q k μ ≃ Σ c : Composition k, (Fin c.length ↪o ℕ) where
  toFun T := ⟨T.comp, T.entries⟩
  invFun x := ⟨x.1, x.2, hreal x.1⟩
  left_inv T := by cases T; rfl
  right_inv x := by cases x; rfl

/-- Shape-change equivalence between `SSYTp p q k μ₁` and `SSYTp p q k μ₂` when both hook
diagrams have the same merged block sizes (Proof of Lemma 4.10, `Paper2rsl.tex`, line 779). -/
def changeShapeSSYTpEquiv {p q k : ℕ} {μ₁ μ₂ : YoungDiagram}
    (hreal₁ : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p q c) μ₁)
    (hreal₂ : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p q c) μ₂) :
    SSYTp p q k μ₁ ≃ SSYTp p q k μ₂ where
  toFun T := ⟨T.comp, T.entries, hreal₂ T.comp⟩
  invFun T := ⟨T.comp, T.entries, hreal₁ T.comp⟩
  left_inv T := by cases T; rfl
  right_inv T := by cases T; rfl

/-- Scale-change equivalence between `SSYTp p 1 k μ₀` and `SSYTp p q k μ` preserving the
composition and variable entries (Proof of Lemma 4.9, `Paper2rsl.tex`, line 753). -/
def scaleSSYTpEquiv {p q k : ℕ} {μ₀ μ : YoungDiagram}
    (hreal₀ : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p 1 c) μ₀)
    (hreal : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p q c) μ) :
    SSYTp p 1 k μ₀ ≃ SSYTp p q k μ where
  toFun T := ⟨T.comp, T.entries, hreal T.comp⟩
  invFun T := ⟨T.comp, T.entries, hreal₀ T.comp⟩
  left_inv T := by cases T; rfl
  right_inv T := by cases T; rfl

private def singleCompOne : Composition 1 := Composition.single 1 zero_lt_one

private theorem subsingleton_composition_one : Subsingleton (Composition 1) :=
  Fintype.card_le_one_iff_subsingleton.mp (by rw [composition_card]; simp)

private theorem subsingleton_fin_singleCompOne : Subsingleton (Fin singleCompOne.length) := by
  have hlen : singleCompOne.length = 1 := by
    rw [← Composition.blocks_length]; rfl
  exact ⟨fun a b ↦ Fin.ext (by have := a.2; have := b.2; omega)⟩

/-- Remark 4 (`Paper2rsl.tex`, lines 687–693): for any $1$-dimensional hook partition
$\mu \in V^r_0$ ($p \ge 3$), `SSYTp p (p ^ (r - 1)) 1 μ` is canonically in bijection with single
entries $n \in \mathbb{N}$. -/
def ssytpV0EquivNat {p r : ℕ} (hp : 3 ≤ p) {μ : YoungDiagram} (hμ : μ ∈ stratumV0 p r) :
    SSYTp p (p ^ (r - 1)) 1 μ ≃ ℕ where
  toFun T := T.entries ⟨0, T.comp.length_pos_iff.mpr zero_lt_one⟩
  invFun n :=
    { comp := singleCompOne
      entries :=
        { toFun := fun _ ↦ n
          inj' := fun a b _ ↦ @Subsingleton.elim _ subsingleton_fin_singleCompOne a b
          map_rel_iff' := fun {a b} ↦ by
            have hab := @Subsingleton.elim _ subsingleton_fin_singleCompOne a b
            subst hab; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩ }
      realizes := by
        rcases mem_stratumV0_iff.mp hμ with ⟨i, hi, rfl⟩
        have hsum := sum_scaledBaseBlockSizes_v0 p r
        rw [← hsum] at hi ⊢
        exact realizesHookShape_mergedBlockSizes hp (Nat.one_le_pow _ _ (by omega)) le_rfl _ hi }
  left_inv T := by
    have hc : T.comp = singleCompOne :=
      @Subsingleton.elim (Composition 1) subsingleton_composition_one _ _
    rcases T with ⟨c, entries, realizes⟩
    dsimp at hc; subst hc
    ext
    · rfl
    · apply heq_of_eq
      ext i
      have hi := @Subsingleton.elim _ subsingleton_fin_singleCompOne i
        ⟨0, singleCompOne.length_pos_iff.mpr zero_lt_one⟩
      subst hi; rfl
  right_inv _ := rfl

private theorem finsupp_finset_sum_apply {ι α β : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih => rw [Finset.sum_insert hxs, Finsupp.add_apply, ih, Finset.sum_insert hxs]

/-- The **$p$-content** (`pContent`, Definition 4.3, `Paper2rsl.tex`, lines 681–686) of a
semistandard $p$-Young tableau `T`, represented as the multi-degree `ℕ →₀ ℕ` assigning to each
variable $j_t$ the box count of the $t$-th merged block. -/
noncomputable def SSYTp.pContent {p q k : ℕ} {μ : YoungDiagram} (T : SSYTp p q k μ) : ℕ →₀ ℕ :=
  ∑ t : Fin T.comp.length, Finsupp.single (T.entries t) (mergedBlockSizeFun p q T.comp t)

theorem SSYTp.pContent_def {p q k : ℕ} {μ : YoungDiagram} (T : SSYTp p q k μ) :
    T.pContent =
      ∑ t : Fin T.comp.length, Finsupp.single (T.entries t) (mergedBlockSizeFun p q T.comp t) := by
  rfl

@[simp]
theorem SSYTp.pContent_apply_entry {p q k : ℕ} {μ : YoungDiagram} (T : SSYTp p q k μ)
    (t : Fin T.comp.length) :
    T.pContent (T.entries t) = mergedBlockSizeFun p q T.comp t := by
  rw [SSYTp.pContent_def, finsupp_finset_sum_apply, Finset.sum_eq_single t]
  · simp
  · intro t' _ hne
    have hinj : T.entries t' ≠ T.entries t := fun h ↦ hne (T.entries.injective h)
    simp [hinj]
  · intro h; exact False.elim (h (Finset.mem_univ t))

theorem SSYTp.pContent_apply_eq_zero_of_notMem {p q k : ℕ} {μ : YoungDiagram}
    (T : SSYTp p q k μ) {v : ℕ} (hv : v ∉ Set.range T.entries) :
    T.pContent v = 0 := by
  rw [SSYTp.pContent_def, finsupp_finset_sum_apply]
  apply Finset.sum_eq_zero
  intro t _
  have hne : T.entries t ≠ v := fun h ↦ hv ⟨t, h⟩
  simp [hne]

/-- Every tableau `T : SSYTp p q k μ` has strictly positive merged block sizes, so
`T.pContent.support` is the exact image of `T.entries`. -/
theorem SSYTp.support_pContent {p q k : ℕ} {μ : YoungDiagram} (T : SSYTp p q k μ) :
    T.pContent.support = Finset.univ.map T.entries.toEmbedding := by
  ext v
  simp only [Finsupp.mem_support_iff, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding]
  constructor
  · intro hv; by_contra hnot; exact hv (T.pContent_apply_eq_zero_of_notMem hnot)
  · rintro ⟨t, rfl⟩
    rw [T.pContent_apply_entry]
    exact (T.realizes.1 _ (List.getElem_mem _)).ne'

theorem SSYTp.card_support_pContent {p q k : ℕ} {μ : YoungDiagram} (T : SSYTp p q k μ) :
    T.pContent.support.card = T.comp.length := by
  rw [T.support_pContent, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Total degree of `T.pContent` equals `(scaledBaseBlockSizes p q k).sum`. -/
theorem SSYTp.sum_pContent {p q k : ℕ} {μ : YoungDiagram} (T : SSYTp p q k μ) :
    (T.pContent.sum fun _ e ↦ e) = (scaledBaseBlockSizes p q k).sum := by
  change (∑ v ∈ T.pContent.support, T.pContent v) = _
  rw [T.support_pContent, Finset.sum_map]
  have hcongr : (∑ t : Fin T.comp.length, T.pContent (T.entries t)) =
      ∑ t : Fin T.comp.length, mergedBlockSizeFun p q T.comp t :=
    Finset.sum_congr rfl fun t _ ↦ T.pContent_apply_entry t
  rw [RelEmbedding.coe_toEmbedding, hcongr, ← List.sum_ofFn, ofFn_mergedBlockSizeFun,
    sum_mergedBlockSizes]

@[simp]
theorem pContent_changeShapeSSYTpEquiv {p q k : ℕ} {μ₁ μ₂ : YoungDiagram}
    (hreal₁ : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p q c) μ₁)
    (hreal₂ : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p q c) μ₂)
    (T : SSYTp p q k μ₁) :
    (changeShapeSSYTpEquiv hreal₁ hreal₂ T).pContent = T.pContent := by rfl

@[simp]
theorem pContent_scaleSSYTpEquiv {p q k : ℕ} {μ₀ μ : YoungDiagram}
    (hreal₀ : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p 1 c) μ₀)
    (hreal : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p q c) μ)
    (T : SSYTp p 1 k μ₀) :
    (scaleSSYTpEquiv hreal₀ hreal T).pContent = q • T.pContent := by
  ext v
  simp only [SSYTp.pContent_def, scaleSSYTpEquiv, finsupp_finset_sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [mergedBlockSizeFun_scale]; simp [Finsupp.single_apply, mul_ite]

@[simp]
theorem pContent_ssytpV0EquivNat_symm {p r : ℕ} (hp : 3 ≤ p) {μ : YoungDiagram}
    (hμ : μ ∈ stratumV0 p r) (n : ℕ) :
    ((ssytpV0EquivNat hp hμ).symm n).pContent = Finsupp.single n (sizeV0 p r) := by
  ext v; rw [SSYTp.pContent_def, finsupp_finset_sum_apply]
  have hlen₀ : singleCompOne.length = 1 := by rw [← Composition.blocks_length]; rfl
  change (∑ t : Fin singleCompOne.length,
    Finsupp.single n (mergedBlockSizeFun p (p ^ (r - 1)) singleCompOne t) v) = _
  have huniv : (Finset.univ : Finset (Fin singleCompOne.length)) = {⟨0, by omega⟩} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact @Subsingleton.elim _ subsingleton_fin_singleCompOne _ _
  rw [huniv, Finset.sum_singleton]
  have hsz : mergedBlockSizeFun p (p ^ (r - 1)) singleCompOne ⟨0, by omega⟩ = sizeV0 p r := by
    have hsum := sum_mergedBlockSizes p (p ^ (r - 1)) singleCompOne
    rw [sum_scaledBaseBlockSizes_v0] at hsum
    have hlen_m : (mergedBlockSizes p (p ^ (r - 1)) singleCompOne).length = 1 := by
      rw [length_mergedBlockSizes, hlen₀]
    rcases hm : mergedBlockSizes p (p ^ (r - 1)) singleCompOne with _ | ⟨x, _ | _⟩
    · simp [hm] at hlen_m
    · rw [hm] at hsum; simp only [mergedBlockSizeFun_def, hm, List.getElem_cons_zero]
      simpa using hsum
    · simp [hm] at hlen_m
  rw [hsz]

/-! ### Part 5: Tableau Monomials, $p$-Content Sets $\mathbb{Q}$, and Lemmas 4.4 & 4.5 -/

/-- Formal power-series monomial $x^{\alpha(T)} \in R\llbracket x_0, x_1, \dots \rrbracket$
associated to `T : SSYTp p q k μ` (Definition 4.2, `Paper2rsl.tex`, line 665). -/
noncomputable def pTableauMonomial (R : Type*) [CommSemiring R] {p q k : ℕ}
    {μ : YoungDiagram} (T : SSYTp p q k μ) : MvPowerSeries ℕ R :=
  MvPowerSeries.monomial T.pContent (1 : R)

theorem pTableauMonomial_def (R : Type*) [CommSemiring R] {p q k : ℕ}
    {μ : YoungDiagram} (T : SSYTp p q k μ) :
    pTableauMonomial R T = MvPowerSeries.monomial T.pContent (1 : R) := by rfl

/-- Explicit product expansion $x^{\alpha(T)} = \prod_{t} X_{j_t}^{\mathrm{blockSize}_t}$
matching Definition 4.2 (`Paper2rsl.tex`, line 665). -/
theorem pTableauMonomial_eq_prod (R : Type*) [CommSemiring R] {p q k : ℕ}
    {μ : YoungDiagram} (T : SSYTp p q k μ) :
    pTableauMonomial R T =
      ∏ t : Fin T.comp.length,
        (MvPowerSeries.X (T.entries t) : MvPowerSeries ℕ R) ^
          mergedBlockSizeFun p q T.comp t := by
  rw [pTableauMonomial_def, MvPowerSeries.monomial_one_eq,
    Finsupp.prod_of_support_subset T.pContent (le_of_eq T.support_pContent) _ (by simp),
    Finset.prod_map, RelEmbedding.coe_toEmbedding]
  exact Finset.prod_congr rfl fun t _ ↦ by rw [T.pContent_apply_entry]

/-- Frobenius monomial power identity under scale factor $q$:
$x^{\alpha(\mathrm{scale}_q(T))} = (x^{\alpha(T)})^q$. -/
theorem pTableauMonomial_scale (R : Type*) [CommSemiring R] {p q k : ℕ} {μ₀ μ : YoungDiagram}
    (hreal₀ : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p 1 c) μ₀)
    (hreal : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p q c) μ)
    (T : SSYTp p 1 k μ₀) :
    pTableauMonomial R (scaleSSYTpEquiv hreal₀ hreal T) = (pTableauMonomial R T) ^ q := by
  rw [pTableauMonomial_def, pTableauMonomial_def, pContent_scaleSSYTpEquiv,
    MvPowerSeries.monomial_pow, one_pow]

/-- **Lemma 4.4 (`\label{lem mp}`, `Paper2rsl.tex`, lines 707–719)**:
$x^{\alpha'} = (x^\alpha)^{p^{r - s}}$ for $\mu \in V^r_s$ and $\mu_0 \in V^s_s$. -/
theorem pTableauMonomial_scale_vs (R : Type*) [CommSemiring R] {p r s : ℕ}
    (hp : 3 ≤ p) (hs : 1 ≤ s) {μ₀ μ : YoungDiagram}
    (hμ₀ : μ₀ ∈ stratumVs p s s) (hμ : μ ∈ stratumVs p r s)
    (T : SSYTp p 1 (2 * s) μ₀) :
    pTableauMonomial R (scaleSSYTpEquiv
      (by simpa using realizesHookShape_of_mem_stratumVs hp hs hμ₀)
      (realizesHookShape_of_mem_stratumVs hp hs hμ) T) =
      (pTableauMonomial R T) ^ (p ^ (r - s)) :=
  pTableauMonomial_scale R _ _ T

/-- **Lemma 4.5 (`\label{lem mp 1}`, `Paper2rsl.tex`, lines 721–726)**:
$x^{\gamma'} = (x^\gamma)^{p^{r - s - 1}}$ for $\mu \in W^r_s$ and $\mu_0 \in W^{s + 1}_s$. -/
theorem pTableauMonomial_scale_ws (R : Type*) [CommSemiring R] {p r s : ℕ}
    (hp : 3 ≤ p) (hs : 1 ≤ s) {μ₀ μ : YoungDiagram}
    (hμ₀ : μ₀ ∈ stratumWs p (s + 1) s) (hμ : μ ∈ stratumWs p r s)
    (T : SSYTp p 1 (2 * s + 1) μ₀) :
    pTableauMonomial R (scaleSSYTpEquiv
      (by simpa using realizesHookShape_of_mem_stratumWs hp hs hμ₀)
      (realizesHookShape_of_mem_stratumWs hp hs hμ) T) =
      (pTableauMonomial R T) ^ (p ^ (r - s - 1)) :=
  pTableauMonomial_scale R _ _ T

/-- Set of all $p$-contents of `SSYTp p q k μ`. -/
noncomputable def pContentSet (p q k : ℕ) (μ : YoungDiagram) : Set (ℕ →₀ ℕ) :=
  Set.range (SSYTp.pContent (p := p) (q := q) (k := k) (μ := μ))

theorem mem_pContentSet_iff {p q k : ℕ} {μ : YoungDiagram} {α : ℕ →₀ ℕ} :
    α ∈ pContentSet p q k μ ↔ ∃ T : SSYTp p q k μ, T.pContent = α := by rfl

/-- Set $\mathbb{Q}^{(r, s)}_{2s}$ of $p$-contents for $V^r_s$ (`Paper2rsl.tex`, lines 673–676). -/
noncomputable def pContentSetVs (p r s : ℕ) : Set (ℕ →₀ ℕ) :=
  pContentSet p (p ^ (r - s)) (2 * s) (hookDiagram (sizeVs p r s) (legMinVs p r s))

/-- Set $\mathbb{Q}^{(r, s)}_{2s + 1}$ of $p$-contents for $W^r_s$ (`lines 677–680`). -/
noncomputable def pContentSetWs (p r s : ℕ) : Set (ℕ →₀ ℕ) :=
  pContentSet p (p ^ (r - s - 1)) (2 * s + 1) (hookDiagram (sizeWs p r s) (legMinWs p r s))

theorem pContentSet_congr {p q k : ℕ} {μ₁ μ₂ : YoungDiagram}
    (hreal₁ : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p q c) μ₁)
    (hreal₂ : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p q c) μ₂) :
    pContentSet p q k μ₁ = pContentSet p q k μ₂ := by
  ext α
  exact ⟨fun ⟨T, hT⟩ ↦ ⟨changeShapeSSYTpEquiv hreal₁ hreal₂ T, hT⟩,
    fun ⟨T, hT⟩ ↦ ⟨(changeShapeSSYTpEquiv hreal₁ hreal₂).symm T, hT⟩⟩

theorem mem_stratumVs_legMinVs {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) :
    hookDiagram (sizeVs p r s) (legMinVs p r s) ∈ stratumVs p r s := by
  rw [mem_stratumVs_iff]; refine ⟨legMinVs p r s, ⟨le_rfl, ?_⟩, rfl⟩
  have := legMinVs_add_pow_eq_legMaxVs (r := r) hp hs
  have : 0 < p ^ (r - s) := pow_pos (by omega) _; omega

theorem mem_stratumWs_legMinWs {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) (hsr : s + 1 ≤ r) :
    hookDiagram (sizeWs p r s) (legMinWs p r s) ∈ stratumWs p r s := by
  rw [mem_stratumWs_iff]; refine ⟨legMinWs p r s, ⟨le_rfl, ?_⟩, rfl⟩
  have := legMinWs_add_pow_eq_legMaxWs hp hs hsr
  have : 0 < p ^ (r - s) := pow_pos (by omega) _; omega

theorem pContentSet_eq_pContentSetVs {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s)
    {μ : YoungDiagram} (hμ : μ ∈ stratumVs p r s) :
    pContentSet p (p ^ (r - s)) (2 * s) μ = pContentSetVs p r s :=
  pContentSet_congr (realizesHookShape_of_mem_stratumVs hp hs hμ)
    (realizesHookShape_of_mem_stratumVs hp hs (mem_stratumVs_legMinVs hp hs))

theorem pContentSet_eq_pContentSetWs {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) (hsr : s + 1 ≤ r)
    {μ : YoungDiagram} (hμ : μ ∈ stratumWs p r s) :
    pContentSet p (p ^ (r - s - 1)) (2 * s + 1) μ = pContentSetWs p r s :=
  pContentSet_congr (realizesHookShape_of_mem_stratumWs hp hs hμ)
    (realizesHookShape_of_mem_stratumWs hp hs (mem_stratumWs_legMinWs hp hs hsr))

theorem pContentSet_scale {p q k : ℕ} {μ₀ μ : YoungDiagram}
    (hreal₀ : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p 1 c) μ₀)
    (hreal : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p q c) μ) :
    pContentSet p q k μ = (q • ·) '' pContentSet p 1 k μ₀ := by
  ext β; simp only [mem_pContentSet_iff, Set.mem_image]; constructor
  · rintro ⟨T', rfl⟩
    refine ⟨((scaleSSYTpEquiv hreal₀ hreal).symm T').pContent, ⟨_, rfl⟩, ?_⟩
    simpa using
      (pContent_scaleSSYTpEquiv hreal₀ hreal ((scaleSSYTpEquiv hreal₀ hreal).symm T')).symm
  · rintro ⟨_, ⟨T, rfl⟩, rfl⟩
    exact ⟨scaleSSYTpEquiv hreal₀ hreal T, pContent_scaleSSYTpEquiv hreal₀ hreal T⟩

/-- Frobenius scaling $\mathbb{Q}^{(r, s)}_{2s} = p^{r - s} \cdot \mathbb{Q}^{(s, s)}_{2s}$. -/
theorem pContentSetVs_eq_image_scale {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) :
    pContentSetVs p r s = (p ^ (r - s) • ·) '' pContentSetVs p s s := by
  rw [pContentSetVs, pContentSetVs]
  have hreal₀ : ∀ c : Composition (2 * s), RealizesHookShape (mergedBlockSizes p 1 c)
      (hookDiagram (sizeVs p s s) (legMinVs p s s)) := by
    simpa using realizesHookShape_of_mem_stratumVs (r := s) hp hs (mem_stratumVs_legMinVs hp hs)
  rw [show p ^ (s - s) = 1 by simp]
  exact pContentSet_scale hreal₀
    (realizesHookShape_of_mem_stratumVs hp hs (mem_stratumVs_legMinVs hp hs))

/-- Frobenius scaling relation
$\mathbb{Q}^{(r, s)}_{2s + 1} = p^{r - s - 1} \cdot \mathbb{Q}^{(s + 1, s)}_{2s + 1}$. -/
theorem pContentSetWs_eq_image_scale {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) (hsr : s + 1 ≤ r) :
    pContentSetWs p r s = (p ^ (r - s - 1) • ·) '' pContentSetWs p (s + 1) s := by
  rw [pContentSetWs, pContentSetWs]
  have hreal₀ : ∀ c : Composition (2 * s + 1), RealizesHookShape (mergedBlockSizes p 1 c)
      (hookDiagram (sizeWs p (s + 1) s) (legMinWs p (s + 1) s)) := by
    simpa using realizesHookShape_of_mem_stratumWs (r := s + 1) hp hs
      (mem_stratumWs_legMinWs hp hs le_rfl)
  rw [show p ^ (s + 1 - s - 1) = 1 by simp]
  exact pContentSet_scale hreal₀
    (realizesHookShape_of_mem_stratumWs hp hs (mem_stratumWs_legMinWs hp hs hsr))

/-! ### Part 6: $p$-Kostka Numbers (Definition 4.8) and Scale/Leg Invariance (Lemma 4.9) -/

/-- On every `pContent` fiber, the map sending a tableau `T` to `T.comp` is injective. -/
theorem ssytp_comp_injective_on_fiber {p q k : ℕ} {μ : YoungDiagram} (α : ℕ →₀ ℕ) :
    Function.Injective (fun x : {T : SSYTp p q k μ // T.pContent = α} ↦ x.1.comp) := by
  rintro ⟨⟨c₁, e₁, r₁⟩, h₁⟩ ⟨⟨c₂, e₂, r₂⟩, h₂⟩ hc
  dsimp at hc; subst hc
  have hsupp₁ : α.support = Finset.univ.map e₁.toEmbedding :=
    h₁ ▸ SSYTp.support_pContent ⟨c₁, e₁, r₁⟩
  have hsupp₂ : α.support = Finset.univ.map e₂.toEmbedding :=
    h₂ ▸ SSYTp.support_pContent ⟨c₁, e₂, r₂⟩
  have hcard : α.support.card = c₁.length := by
    rw [hsupp₁, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have he₁ : e₁ = α.support.orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique' hcard fun x ↦ by
      rw [hsupp₁]; exact Finset.mem_map_of_mem _ (Finset.mem_univ x)
  have he₂ : e₂ = α.support.orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique' hcard fun x ↦ by
      rw [hsupp₂]; exact Finset.mem_map_of_mem _ (Finset.mem_univ x)
  have he_eq : e₁ = e₂ := he₁.trans he₂.symm
  subst he_eq; rfl

/-- Every `pContent` fiber `{T : SSYTp p q k μ // T.pContent = α}` is unconditionally finite. -/
instance instFiniteSSYTpFiber (p q k : ℕ) (μ : YoungDiagram) (α : ℕ →₀ ℕ) :
    Finite {T : SSYTp p q k μ // T.pContent = α} :=
  Finite.of_injective _ (ssytp_comp_injective_on_fiber α)

/-- Every `SSYTp p q k μ` type is countable. -/
instance instCountableSSYTp (p q k : ℕ) (μ : YoungDiagram) : Countable (SSYTp p q k μ) := by
  refine Function.Injective.countable
    (f := fun T : SSYTp p q k μ ↦ (⟨T.comp, ⇑T.entries⟩ : Σ c : Composition k, Fin c.length → ℕ))
    ?_
  rintro ⟨c₁, e₁, r₁⟩ ⟨c₂, e₂, r₂⟩ h
  have hc : c₁ = c₂ := congrArg Sigma.fst h; subst hc
  have he' : e₁ = e₂ := RelEmbedding.ext (congrFun (eq_of_heq (Sigma.mk.inj h).2))
  subst he'; rfl

/-- For $p \ge 3$ and $q \ge 1$, `SSYTp.pContent` is injective on `SSYTp p q k μ`. -/
theorem ssytp_pContent_injective {p q k : ℕ} (hp : 3 ≤ p) (hq : 1 ≤ q) {μ : YoungDiagram} :
    Function.Injective (SSYTp.pContent (p := p) (q := q) (k := k) (μ := μ)) := by
  intro T₁ T₂ hα
  have hlen : T₁.comp.length = T₂.comp.length := by
    rw [← T₁.card_support_pContent, ← T₂.card_support_pContent, hα]
  let e₂' : Fin T₁.comp.length ↪o ℕ :=
    (Fin.castOrderIso hlen).toOrderEmbedding.trans T₂.entries
  have he₁ : T₁.entries = T₁.pContent.support.orderEmbOfFin T₁.card_support_pContent :=
    Finset.orderEmbOfFin_unique' T₁.card_support_pContent fun x ↦ by
      rw [T₁.support_pContent]; exact Finset.mem_map_of_mem _ (Finset.mem_univ x)
  have he₂ : e₂' = T₁.pContent.support.orderEmbOfFin T₁.card_support_pContent :=
    Finset.orderEmbOfFin_unique' T₁.card_support_pContent fun x ↦ by
      rw [hα, T₂.support_pContent]; exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
  have hentries : ∀ i : Fin T₁.comp.length, T₁.entries i = T₂.entries (Fin.cast hlen i) :=
    fun i ↦ congrArg (fun f : Fin T₁.comp.length ↪o ℕ ↦ f i) (he₁.trans he₂.symm)
  have hblocks : mergedBlockSizes p q T₁.comp = mergedBlockSizes p q T₂.comp := by
    apply List.ext_getElem (by rw [length_mergedBlockSizes, length_mergedBlockSizes, hlen])
    intro i hi₁ hi₂; rw [length_mergedBlockSizes] at hi₁ hi₂
    have hv₁ := T₁.pContent_apply_entry ⟨i, hi₁⟩
    rw [hα, hentries ⟨i, hi₁⟩, show Fin.cast hlen ⟨i, hi₁⟩ = ⟨i, hi₂⟩ from rfl,
      T₂.pContent_apply_entry] at hv₁
    exact hv₁.symm
  exact congrArg Subtype.val (ssytp_comp_injective_on_fiber T₂.pContent
    (a₁ := ⟨T₁, hα⟩) (a₂ := ⟨T₂, rfl⟩) (mergedBlockSizes_injective hp hq hblocks))

/-- **Definition 4.8 (`Paper2rsl.tex`, lines 742–744)**: the **$p$-Kostka number**
`pKostka p q k μ α` is the number of `SSYTp` of shape `μ` with $p$-content `α`. -/
noncomputable def pKostka (p q k : ℕ) (μ : YoungDiagram) (α : ℕ →₀ ℕ) : ℕ :=
  Nat.card {T : SSYTp p q k μ // T.pContent = α}

theorem pKostka_def (p q k : ℕ) (μ : YoungDiagram) (α : ℕ →₀ ℕ) :
    pKostka p q k μ α = Nat.card {T : SSYTp p q k μ // T.pContent = α} := by rfl

/-- Stratum-level $p$-Kostka number $K_{\lambda(p^{r - s}(2s)), \alpha}$ for $V^r_s$. -/
noncomputable def pKostkaVs (p r s : ℕ) (α : ℕ →₀ ℕ) : ℕ :=
  pKostka p (p ^ (r - s)) (2 * s) (hookDiagram (sizeVs p r s) (legMinVs p r s)) α

/-- Stratum-level $p$-Kostka number $K_{\lambda(p^{r - s - 1}(2s + 1)), \gamma}$ for $W^r_s$. -/
noncomputable def pKostkaWs (p r s : ℕ) (γ : ℕ →₀ ℕ) : ℕ :=
  pKostka p (p ^ (r - s - 1)) (2 * s + 1) (hookDiagram (sizeWs p r s) (legMinWs p r s)) γ

theorem pKostka_congr {p q k : ℕ} {μ₁ μ₂ : YoungDiagram}
    (hreal₁ : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p q c) μ₁)
    (hreal₂ : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p q c) μ₂)
    (α : ℕ →₀ ℕ) :
    pKostka p q k μ₁ α = pKostka p q k μ₂ α :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨changeShapeSSYTpEquiv hreal₁ hreal₂ x.1, x.2⟩
      invFun := fun y ↦ ⟨(changeShapeSSYTpEquiv hreal₁ hreal₂).symm y.1, y.2⟩
      left_inv := fun x ↦ Subtype.ext ((changeShapeSSYTpEquiv hreal₁ hreal₂).left_inv x.1)
      right_inv := fun y ↦ Subtype.ext ((changeShapeSSYTpEquiv hreal₁ hreal₂).right_inv y.1) }

theorem pKostka_eq_pKostkaVs {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s)
    {μ : YoungDiagram} (hμ : μ ∈ stratumVs p r s) (α : ℕ →₀ ℕ) :
    pKostka p (p ^ (r - s)) (2 * s) μ α = pKostkaVs p r s α :=
  pKostka_congr (realizesHookShape_of_mem_stratumVs hp hs hμ)
    (realizesHookShape_of_mem_stratumVs hp hs (mem_stratumVs_legMinVs hp hs)) α

theorem pKostka_eq_pKostkaWs {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) (hsr : s + 1 ≤ r)
    {μ : YoungDiagram} (hμ : μ ∈ stratumWs p r s) (γ : ℕ →₀ ℕ) :
    pKostka p (p ^ (r - s - 1)) (2 * s + 1) μ γ = pKostkaWs p r s γ :=
  pKostka_congr (realizesHookShape_of_mem_stratumWs hp hs hμ)
    (realizesHookShape_of_mem_stratumWs hp hs (mem_stratumWs_legMinWs hp hs hsr)) γ

theorem smul_finsupp_injective {q : ℕ} (hq : 1 ≤ q) :
    Function.Injective (fun α : ℕ →₀ ℕ ↦ q • α) := fun α₁ α₂ h ↦ by
  ext v
  exact Nat.eq_of_mul_eq_mul_left hq (by simpa using congrArg (fun f : ℕ →₀ ℕ ↦ f v) h)

/-- General scale invariance of `pKostka`: for $q \ge 1$,
`pKostka p q k μ (q • α) = pKostka p 1 k μ₀ α`. -/
theorem pKostka_scale {p q k : ℕ} (hq : 1 ≤ q) {μ₀ μ : YoungDiagram}
    (hreal₀ : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p 1 c) μ₀)
    (hreal : ∀ c : Composition k, RealizesHookShape (mergedBlockSizes p q c) μ)
    (α : ℕ →₀ ℕ) :
    pKostka p q k μ (q • α) = pKostka p 1 k μ₀ α :=
  (Nat.card_congr
    { toFun := fun x ↦ ⟨scaleSSYTpEquiv hreal₀ hreal x.1, by rw [pContent_scaleSSYTpEquiv, x.2]⟩
      invFun := fun y ↦
        ⟨(scaleSSYTpEquiv hreal₀ hreal).symm y.1, smul_finsupp_injective hq <| by
          have h := pContent_scaleSSYTpEquiv hreal₀ hreal
            ((scaleSSYTpEquiv hreal₀ hreal).symm y.1)
          rw [Equiv.apply_symm_apply] at h; exact h.symm.trans y.2⟩
      left_inv := fun x ↦ Subtype.ext ((scaleSSYTpEquiv hreal₀ hreal).left_inv x.1)
      right_inv := fun y ↦ Subtype.ext ((scaleSSYTpEquiv hreal₀ hreal).right_inv y.1) }).symm

/-- **Lemma 4.9.1 (`\label{kostka}`, `Paper2rsl.tex`, lines 747, 753)**:
$K_{\lambda(p^{r - s}(2s)), p^{r - s}\alpha} = K_{\lambda(2s), \alpha}$ for $p \ge 3$ and
$1 \le s \le r$. -/
theorem pKostkaVs_scale {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) (α : ℕ →₀ ℕ) :
    pKostkaVs p r s (p ^ (r - s) • α) = pKostkaVs p s s α := by
  rw [pKostkaVs, pKostkaVs]
  have hreal₀ : ∀ c : Composition (2 * s), RealizesHookShape (mergedBlockSizes p 1 c)
      (hookDiagram (sizeVs p s s) (legMinVs p s s)) := by
    simpa using realizesHookShape_of_mem_stratumVs (r := s) hp hs (mem_stratumVs_legMinVs hp hs)
  rw [show p ^ (s - s) = 1 by simp]
  exact pKostka_scale (Nat.one_le_pow _ _ (by omega)) hreal₀
    (realizesHookShape_of_mem_stratumVs hp hs (mem_stratumVs_legMinVs hp hs)) α

/-- **Lemma 4.9.2 (`\label{kostka}`, `Paper2rsl.tex`, lines 748, 754)**:
$K_{\lambda(p^{r - s - 1}(2s + 1)), p^{r - s - 1}\gamma} = K_{\lambda(2s + 1), \gamma}$ for
$p \ge 3$, $1 \le s$, and $s + 1 \le r$. -/
theorem pKostkaWs_scale {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) (hsr : s + 1 ≤ r)
    (γ : ℕ →₀ ℕ) :
    pKostkaWs p r s (p ^ (r - s - 1) • γ) = pKostkaWs p (s + 1) s γ := by
  rw [pKostkaWs, pKostkaWs]
  have hreal₀ : ∀ c : Composition (2 * s + 1), RealizesHookShape (mergedBlockSizes p 1 c)
      (hookDiagram (sizeWs p (s + 1) s) (legMinWs p (s + 1) s)) := by
    simpa using realizesHookShape_of_mem_stratumWs (r := s + 1) hp hs
      (mem_stratumWs_legMinWs hp hs le_rfl)
  rw [show p ^ (s + 1 - s - 1) = 1 by simp]
  exact pKostka_scale (Nat.one_le_pow _ _ (by omega)) hreal₀
    (realizesHookShape_of_mem_stratumWs hp hs (mem_stratumWs_legMinWs hp hs hsr)) γ

theorem pKostka_eq_zero_of_notMem {p q k : ℕ} {μ : YoungDiagram} {α : ℕ →₀ ℕ}
    (h : α ∉ pContentSet p q k μ) :
    pKostka p q k μ α = 0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨T, hT⟩ ↦ h ⟨T, hT⟩⟩)

theorem pKostka_eq_one_of_mem {p q k : ℕ} (hp : 3 ≤ p) (hq : 1 ≤ q) {μ : YoungDiagram}
    {α : ℕ →₀ ℕ} (h : α ∈ pContentSet p q k μ) :
    pKostka p q k μ α = 1 := by
  rcases h with ⟨T₀, rfl⟩
  have _ : Unique {T : SSYTp p q k μ // T.pContent = T₀.pContent} :=
    { default := ⟨T₀, rfl⟩
      uniq := fun ⟨T, hT⟩ ↦ Subtype.ext (ssytp_pContent_injective hp hq hT) }
  exact Nat.card_unique

theorem pKostka_pos_iff_mem_pContentSet {p q k : ℕ} {μ : YoungDiagram} {α : ℕ →₀ ℕ} :
    0 < pKostka p q k μ α ↔ α ∈ pContentSet p q k μ := by
  rw [pKostka_def, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨T, hT⟩, _⟩ ↦ ⟨T, hT⟩, fun ⟨T, hT⟩ ↦ ⟨⟨T, hT⟩, inferInstance⟩⟩

theorem pKostkaV0_eq_one {p r : ℕ} (hp : 3 ≤ p) {μ : YoungDiagram} (hμ : μ ∈ stratumV0 p r)
    (i : ℕ) :
    pKostka p (p ^ (r - 1)) 1 μ (Finsupp.single i (sizeV0 p r)) = 1 :=
  pKostka_eq_one_of_mem hp (Nat.one_le_pow _ _ (by omega))
    ⟨(ssytpV0EquivNat hp hμ).symm i, pContent_ssytpV0EquivNat_symm hp hμ i⟩

theorem pKostkaV0_eq_zero {p r : ℕ} (hp : 3 ≤ p) {μ : YoungDiagram} (hμ : μ ∈ stratumV0 p r)
    {α : ℕ →₀ ℕ} (hα : ∀ i : ℕ, α ≠ Finsupp.single i (sizeV0 p r)) :
    pKostka p (p ^ (r - 1)) 1 μ α = 0 := by
  refine pKostka_eq_zero_of_notMem fun ⟨T, hT⟩ ↦ hα (ssytpV0EquivNat hp hμ T) ?_
  subst hT
  have h := pContent_ssytpV0EquivNat_symm hp hμ (ssytpV0EquivNat hp hμ T)
  rw [Equiv.symm_apply_apply] at h; exact h

/-- Counterexample to the printed $p^{r - s}$ exponent in Lemma 4.10.2 (`Paper2rsl.tex`,
line 773): for $p = 3, r = 3, s = 1$, the printed upper bound $(s + 1) p^{r - s} (p - 1) = 36$
exceeds the box count `sizeWs 3 3 1 = 15`, and leg $k = 12$ lies in the printed interval
$[6, 36)$ while `hookDiagram (sizeWs 3 3 1) 12 ∉ stratumWs 3 3 1`. -/
theorem lemma_4_10_printed_leg_bound_exceeds_sizeWs :
    (1 + 1) * 3 ^ (3 - 1) * (3 - 1) = 36 ∧
    sizeWs 3 3 1 = 15 ∧
    legMaxWs 3 3 1 = 12 ∧
    sizeWs 3 3 1 < (1 + 1) * 3 ^ (3 - 1) * (3 - 1) ∧
    12 ∈ Finset.Ico (3 ^ (3 - 1) * (1 * 3 - (1 + 1))) ((1 + 1) * 3 ^ (3 - 1) * (3 - 1)) ∧
    hookDiagram (sizeWs 3 3 1) 12 ∉ stratumWs 3 3 1 := by
  refine ⟨by decide, by rw [sizeWs_def]; decide, by rw [legMaxWs_def]; decide,
    by rw [sizeWs_def]; decide, by decide, fun h ↦ ?_⟩
  rcases mem_stratumWs_iff.mp h with ⟨j, ⟨_, hj⟩, heq⟩
  have hlt1 : j < sizeWs 3 3 1 := lt_of_lt_of_le hj (legMaxWs_le_sizeWs (by decide) le_rfl)
  have hlt2 : 12 < sizeWs 3 3 1 := by rw [sizeWs_def]; decide
  have hj12 : j = 12 := ((hookDiagram_eq_iff hlt1 hlt2).mp heq).2
  rw [legMaxWs_def] at hj
  omega

end Papers.arxiv_2507_00580

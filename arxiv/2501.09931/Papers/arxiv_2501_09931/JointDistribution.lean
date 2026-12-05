module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck, "Further Results for the
   Capacity Statistic Distribution on Compositions of 1's and 2's", arXiv:2501.09931 (v1),
   https://arxiv.org/abs/2501.09931. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09931.Defs

/-!
# Capacity Statistic Distribution on Compositions of 1's and 2's: Joint Distribution

Last-part restricted distributions, recurrences, and benchmark expansion for Section 3
("A further polynomial generalization") of Mark Shattuck, *Further Results for the Capacity
Statistic Distribution on Compositions of 1's and 2's* (`arXiv:2501.09931v1`), proved under standard
Lean axioms.

We restrict the joint distribution $\mathbf{b}_n(y; p, q) = \sum_{\pi \in \mathcal{B}_n}
p^{\tau(\pi)} q^{\sigma(\pi)} y^{\mathrm{cap}(\pi)}$ to compositions ending in `1` or `2`,
define the corresponding restricted formal power series $F^{(1)}(x)$ and $F^{(2)}(x)$, prove
the boundary identities and combinatorial recurrences for $\mathbf{b}_n^{(1)}$ and
$\mathbf{b}_n^{(2)}$, and evaluate the benchmark polynomial $\mathbf{b}_6(y; p, q)$.

## Main declarations

* `jointDistLastOne`, `jointDistLastTwo`, `jointGenSeriesLastOne`, `jointGenSeriesLastTwo`:
  last-part restricted distributions $\mathbf{b}_n^{(1)}, \mathbf{b}_n^{(2)}$ and their formal
  power series $F^{(1)}(x), F^{(2)}(x)$.
* `jointDistLastOne_zero`, `jointDistLastTwo_zero`, `jointDistLastTwo_one`,
  `jointDist_eq_add_last`, `jointDistLastOne_eq`, `jointDistLastTwo_eq`: boundary vanishing
  identities, final-block partition, and last-part combinatorial recurrences.
* `jointDist_six`, `jointDist_six_one_one`: benchmark polynomial $\mathbf{b}_6(y; p, q)$ and
  its specialization $b_6(y) = 10 + 2 y + y^2$ at $p = q = 1$.

## Source correspondence

* Section 3, benchmark $\mathbf{b}_6(y; p, q)$ (`main.tex`, lines 386–391): `jointDist_six`,
  `jointDist_six_one_one`.
* Section 3, last-part restricted distributions and recurrences (`main.tex`, lines 402–407):
  `jointDistLastOne`, `jointDistLastTwo`, `jointGenSeriesLastOne`, `jointGenSeriesLastTwo`,
  `jointDistLastOne_zero`, `jointDistLastTwo_zero`, `jointDistLastTwo_one`,
  `jointDist_eq_add_last`, `jointDistLastOne_eq`, `jointDistLastTwo_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09931

/-! ### Last-part restricted distributions and recurrences -/

/-- Restriction $\mathbf{b}_n^{(1)}(y; p, q)$ of `jointDist y p q n` to compositions in
`binCompositions n` whose last part equals `1` (equal to `0` at `n = 0`). -/
def jointDistLastOne {R : Type*} [CommSemiring R] (y p q : R) (n : ℕ) : R :=
  ∑ π ∈ (binCompositions n).filter (fun π ↦ π.blocks.getLast? = some 1),
    p ^ tau π * q ^ sigma π * y ^ cap π

/-- Unfolding equation for `jointDistLastOne`. -/
theorem jointDistLastOne_def {R : Type*} [CommSemiring R] (y p q : R) (n : ℕ) :
    jointDistLastOne y p q n =
      ∑ π ∈ (binCompositions n).filter (fun π ↦ π.blocks.getLast? = some 1),
        p ^ tau π * q ^ sigma π * y ^ cap π := by rfl

/-- Restriction $\mathbf{b}_n^{(2)}(y; p, q)$ of `jointDist y p q n` to compositions in
`binCompositions n` whose last part equals `2` (equal to `0` at `n = 0`). -/
def jointDistLastTwo {R : Type*} [CommSemiring R] (y p q : R) (n : ℕ) : R :=
  ∑ π ∈ (binCompositions n).filter (fun π ↦ π.blocks.getLast? = some 2),
    p ^ tau π * q ^ sigma π * y ^ cap π

/-- Unfolding equation for `jointDistLastTwo`. -/
theorem jointDistLastTwo_def {R : Type*} [CommSemiring R] (y p q : R) (n : ℕ) :
    jointDistLastTwo y p q n =
      ∑ π ∈ (binCompositions n).filter (fun π ↦ π.blocks.getLast? = some 2),
        p ^ tau π * q ^ sigma π * y ^ cap π := by rfl

/-- Generating series $F^{(1)}(x) = \sum_{n \ge 1} \mathbf{b}_n^{(1)}(y; p, q) x^n$. -/
def jointGenSeriesLastOne {R : Type*} [CommSemiring R] (y p q : R) : PowerSeries R :=
  PowerSeries.mk (jointDistLastOne y p q)

/-- Unfolding equation for `jointGenSeriesLastOne`. -/
theorem jointGenSeriesLastOne_def {R : Type*} [CommSemiring R] (y p q : R) :
    jointGenSeriesLastOne y p q = PowerSeries.mk (jointDistLastOne y p q) := by rfl

/-- Extracting `[x^n] F^{(1)}(x)` yields `jointDistLastOne y p q n`. -/
@[simp, grind =]
theorem coeff_jointGenSeriesLastOne {R : Type*} [CommSemiring R] (y p q : R) (n : ℕ) :
    PowerSeries.coeff n (jointGenSeriesLastOne y p q) = jointDistLastOne y p q n := by
  rw [jointGenSeriesLastOne_def, PowerSeries.coeff_mk]

/-- Generating series $F^{(2)}(x) = \sum_{n \ge 1} \mathbf{b}_n^{(2)}(y; p, q) x^n$. -/
def jointGenSeriesLastTwo {R : Type*} [CommSemiring R] (y p q : R) : PowerSeries R :=
  PowerSeries.mk (jointDistLastTwo y p q)

/-- Unfolding equation for `jointGenSeriesLastTwo`. -/
theorem jointGenSeriesLastTwo_def {R : Type*} [CommSemiring R] (y p q : R) :
    jointGenSeriesLastTwo y p q = PowerSeries.mk (jointDistLastTwo y p q) := by rfl

/-- Extracting `[x^n] F^{(2)}(x)` yields `jointDistLastTwo y p q n`. -/
@[simp, grind =]
theorem coeff_jointGenSeriesLastTwo {R : Type*} [CommSemiring R] (y p q : R) (n : ℕ) :
    PowerSeries.coeff n (jointGenSeriesLastTwo y p q) = jointDistLastTwo y p q n := by
  rw [jointGenSeriesLastTwo_def, PowerSeries.coeff_mk]

private lemma getLast?_eq_some_iff {α : Type*} {l : List α} {a : α} :
    l.getLast? = some a ↔ ∃ l', l = l' ++ [a] := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton t b _ =>
    have hlast : (t ++ [b]).getLast? = some b := by simp
    rw [hlast, Option.some.injEq]
    refine ⟨fun h ↦ ⟨t, by subst h; rfl⟩, fun ⟨l', h⟩ ↦ ?_⟩
    have hrev := congrArg List.reverse h
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons.injEq] at hrev
    exact hrev.1

private lemma append_singleton_inj {α : Type*} {l₁ l₂ : List α} {a b : α}
    (h : l₁ ++ [a] = l₂ ++ [b]) : l₁ = l₂ ∧ a = b := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons.injEq, List.reverse_inj] at hrev
  exact ⟨hrev.2, hrev.1⟩

private lemma dropLast_append_singleton {α : Type*} (l : List α) (a : α) :
    (l ++ [a]).dropLast = l := by simp

/-- At `n = 0`, the empty composition has no last part, so `jointDistLastOne y p q 0 = 0`. -/
@[simp, grind =]
theorem jointDistLastOne_zero {R : Type*} [CommSemiring R] (y p q : R) :
    jointDistLastOne y p q 0 = 0 := by
  rw [jointDistLastOne_def, Finset.sum_eq_zero]; intro π hπ
  have hnil : π.blocks = [] := π.blocks_eq_nil.mpr rfl
  simp [hnil] at hπ

/-- At `n = 0`, the empty composition has no last part, so `jointDistLastTwo y p q 0 = 0`. -/
@[simp, grind =]
theorem jointDistLastTwo_zero {R : Type*} [CommSemiring R] (y p q : R) :
    jointDistLastTwo y p q 0 = 0 := by
  rw [jointDistLastTwo_def, Finset.sum_eq_zero]; intro π hπ
  have hnil : π.blocks = [] := π.blocks_eq_nil.mpr rfl
  simp [hnil] at hπ

/-- No composition of `1` ends in a block of size `2`, so $\mathbf{b}_1^{(2)}(y; p, q) = 0$. -/
@[simp, grind =]
theorem jointDistLastTwo_one {R : Type*} [CommSemiring R] (y p q : R) :
    jointDistLastTwo y p q 1 = 0 := by
  rw [jointDistLastTwo_def, Finset.sum_eq_zero]; intro π hπ
  obtain ⟨_, ⟨l', hl'⟩⟩ := (Finset.mem_filter.mp hπ).imp_right getLast?_eq_some_iff.mp
  have hsum : (l' ++ [2]).sum = 1 := hl' ▸ π.blocks_sum
  simp only [List.sum_append, List.sum_singleton] at hsum; omega

/-- For `1 ≤ n`, partitioning `binCompositions n` by its last part yields
$\mathbf{b}_n(y; p, q) = \mathbf{b}_n^{(1)}(y; p, q) + \mathbf{b}_n^{(2)}(y; p, q)$. -/
theorem jointDist_eq_add_last {R : Type*} [CommSemiring R] (y p q : R) {n : ℕ} (hn : 1 ≤ n) :
    jointDist y p q n = jointDistLastOne y p q n + jointDistLastTwo y p q n := by
  rw [jointDist_def, jointDistLastOne_def, jointDistLastTwo_def, ← Finset.sum_union]
  · congr 1; ext π
    simp only [Finset.mem_union, Finset.mem_filter, mem_binCompositions_iff]
    refine ⟨fun hbin ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hne : π.blocks ≠ [] := by
      intro hnil; have hsum := π.blocks_sum; rw [hnil, List.sum_nil] at hsum; omega
    have hlast := List.getLast?_eq_some_getLast hne
    rcases hbin _ (List.getLast_mem hne) with h1 | h2
    · exact Or.inl ⟨hbin, hlast.trans (congrArg some h1)⟩
    · exact Or.inr ⟨hbin, hlast.trans (congrArg some h2)⟩
  · refine Finset.disjoint_left.mpr fun π h1 h2 ↦ ?_
    have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2; simp at this

/-- Appending a terminal `1` establishes
$\mathbf{b}_n^{(1)}(y; p, q) = p \mathbf{b}_{n-1}(y; p, q)$ for all `1 ≤ n`. -/
theorem jointDistLastOne_eq {R : Type*} [CommSemiring R] (y p q : R) {n : ℕ} (hn : 1 ≤ n) :
    jointDistLastOne y p q n = p * jointDist y p q (n - 1) := by
  rw [jointDistLastOne_def, jointDist_def, Finset.mul_sum]
  refine Finset.sum_bij
    (fun π hπ ↦ mkComposition π.blocks.dropLast
      (fun b hb ↦ π.blocks_pos (List.dropLast_subset _ hb))
      (by
        obtain ⟨l', hl'⟩ := getLast?_eq_some_iff.mp (Finset.mem_filter.mp hπ).2
        have hsum : (l' ++ [1]).sum = n := hl' ▸ π.blocks_sum
        rw [hl', dropLast_append_singleton]
        simp only [List.sum_append, List.sum_singleton] at hsum; omega))
    ?_ ?_ ?_ ?_
  · intro π hπ; rw [Finset.mem_filter, mem_binCompositions_iff] at hπ
    rw [mem_binCompositions_iff, blocks_mkComposition]
    exact fun b hb ↦ hπ.1 b (List.dropLast_subset _ hb)
  · intro π₁ hπ₁ π₂ hπ₂ heq
    obtain ⟨l₁, hl₁⟩ := getLast?_eq_some_iff.mp (Finset.mem_filter.mp hπ₁).2
    obtain ⟨l₂, hl₂⟩ := getLast?_eq_some_iff.mp (Finset.mem_filter.mp hπ₂).2
    have hblocks := congrArg Composition.blocks heq
    simp only [blocks_mkComposition, hl₁, hl₂, dropLast_append_singleton] at hblocks
    exact Composition.ext (by rw [hl₁, hl₂, hblocks])
  · intro π' hπ'; rw [mem_binCompositions_iff] at hπ'
    refine ⟨mkComposition (π'.blocks ++ [1])
      (fun b hb ↦ (List.mem_append.mp hb).elim (fun h ↦ π'.blocks_pos h)
        (fun h ↦ by simp [List.mem_singleton.mp h]))
      (by rw [List.sum_append, List.sum_singleton, π'.blocks_sum]; omega), ?_,
      Composition.ext (by simp)⟩
    rw [Finset.mem_filter, mem_binCompositions_iff, blocks_mkComposition, getLast?_eq_some_iff]
    exact ⟨fun b hb ↦ (List.mem_append.mp hb).elim (hπ' b)
      (fun h ↦ Or.inl (List.mem_singleton.mp h)), ⟨π'.blocks, rfl⟩⟩
  · intro π hπ; rw [Finset.mem_filter, mem_binCompositions_iff] at hπ
    obtain ⟨l', hl'⟩ := getLast?_eq_some_iff.mp hπ.2
    have hl'_bin : ∀ b ∈ l', b = 1 ∨ b = 2 := fun b hb ↦
      hπ.1 b (hl' ▸ List.mem_append_left _ hb)
    rw [tau_def, tau_def, sigma_eq_listSigma, sigma_eq_listSigma, cap_eq_listCap, cap_eq_listCap]
    simp only [blocks_mkComposition, hl', dropLast_append_singleton, List.count_append,
      List.count_singleton_self, listSigma_append_one, listCap_append_one hl'_bin, pow_add,
      pow_one]
    ring

private lemma listSigma_append_replicate_one (l : List ℕ) (m : ℕ) :
    listSigma (l ++ List.replicate m 1) = listSigma l := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ', ← List.append_assoc, listSigma_append_one, ih]

private lemma listSigma_replicate_one (m : ℕ) : listSigma (List.replicate m 1) = 0 := by
  simpa using listSigma_append_replicate_one [] m

private lemma eq_replicate_one_of_two_notMem {l : List ℕ}
    (hl : ∀ b ∈ l, b = 1 ∨ b = 2) (h2 : 2 ∉ l) :
    l = List.replicate l.sum 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a = 1 := (hl a List.mem_cons_self).resolve_right
      fun h2' ↦ h2 (h2' ▸ List.mem_cons_self)
    subst ha
    have ht := ih (fun b hb ↦ hl b (List.mem_cons_of_mem _ hb))
      (fun hm ↦ h2 (List.mem_cons_of_mem _ hm))
    calc
      1 :: t = 1 :: List.replicate t.sum 1 := congrArg (1 :: ·) ht
      _ = List.replicate (t.sum + 1) 1 := List.replicate_succ.symm
      _ = List.replicate (1 :: t).sum 1 := by rw [List.sum_cons, add_comm]

private lemma eq_append_two_replicate_one_of_two_mem {l : List ℕ}
    (hl : ∀ b ∈ l, b = 1 ∨ b = 2) (h2 : 2 ∈ l) :
    ∃ l₀ r, (∀ b ∈ l₀, b = 1 ∨ b = 2) ∧ l = l₀ ++ [2] ++ List.replicate r 1 := by
  induction l using List.reverseRecOn with
  | nil => simp at h2
  | append_singleton t b ih =>
    have ht : ∀ x ∈ t, x = 1 ∨ x = 2 := fun x hx ↦ hl x (List.mem_append_left _ hx)
    rcases hl b (List.mem_append_right _ (List.mem_singleton_self b)) with rfl | rfl
    · obtain ⟨l₀, r, hl₀, rfl⟩ := ih ht (by simpa using h2)
      exact ⟨l₀, r + 1, hl₀, by simp [List.replicate_succ', List.append_assoc]⟩
    · exact ⟨t, 0, ht, by simp⟩

private lemma append_two_replicate_one_inj {l₀ l₀' : List ℕ} {r r' : ℕ}
    (h : l₀ ++ [2] ++ List.replicate r 1 = l₀' ++ [2] ++ List.replicate r' 1) :
    l₀ = l₀' ∧ r = r' := by
  induction r generalizing r' with
  | zero =>
    rcases r' with _ | r'
    · simp only [List.replicate_zero, List.append_nil] at h
      exact ⟨(append_singleton_inj h).1, rfl⟩
    · rw [List.replicate_zero, List.append_nil, List.replicate_succ', ← List.append_assoc] at h
      have := (append_singleton_inj h).2; omega
  | succ r ih =>
    rcases r' with _ | r'
    · rw [List.replicate_zero, List.append_nil, List.replicate_succ', ← List.append_assoc] at h
      have := (append_singleton_inj h).2; omega
    · rw [List.replicate_succ', List.replicate_succ', ← List.append_assoc,
        ← List.append_assoc] at h
      obtain ⟨hl, rfl⟩ := ih (append_singleton_inj h).1; exact ⟨hl, rfl⟩

/-- Decomposition by the run of `1`s immediately preceding the terminal `2` establishes
$\mathbf{b}_n^{(2)}(y; p, q) = p^{n-2} q^{n-1} + \sum_{j=2}^{n-2} (p y)^{j-2} q^{n-1}
\mathbf{b}_{n-j}^{(2)}(y; p, q)$ for all `2 ≤ n`. -/
theorem jointDistLastTwo_eq {R : Type*} [CommSemiring R] (y p q : R) {n : ℕ} (hn : 2 ≤ n) :
    jointDistLastTwo y p q n =
      p ^ (n - 2) * q ^ (n - 1) +
        ∑ j ∈ Finset.Icc 2 (n - 2),
          (p * y) ^ (j - 2) * q ^ (n - 1) * jointDistLastTwo y p q (n - j) := by
  classical
  let S2 : ∀ m, Finset (Composition m) := fun m ↦
    (binCompositions m).filter (fun π ↦ π.blocks.getLast? = some 2)
  let π₀ : Composition n := mkComposition (List.replicate (n - 2) 1 ++ [2])
    (fun b hb ↦ (List.mem_append.mp hb).elim
      (fun h ↦ by rw [List.eq_of_mem_replicate h]; omega)
      (fun h ↦ by rw [List.mem_singleton.mp h]; omega))
    (by rw [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, List.sum_singleton]; omega)
  have hπ₀_mem : π₀ ∈ S2 n := by
    rw [Finset.mem_filter, mem_binCompositions_iff, blocks_mkComposition, getLast?_eq_some_iff]
    exact ⟨fun b hb ↦ (List.mem_append.mp hb).elim (fun h ↦ Or.inl (List.eq_of_mem_replicate h))
      (fun h ↦ Or.inr (List.mem_singleton.mp h)), ⟨List.replicate (n - 2) 1, rfl⟩⟩
  have hπ₀_wt : p ^ tau π₀ * q ^ sigma π₀ * y ^ cap π₀ = p ^ (n - 2) * q ^ (n - 1) := by
    have hbin₀ : ∀ b ∈ List.replicate (n - 2) 1 ++ [2], b = 1 ∨ b = 2 := by
      have h := (mem_binCompositions_iff π₀).mp (Finset.mem_filter.mp hπ₀_mem).1
      simpa only [π₀, blocks_mkComposition] using h
    have hcap₀ : listCap (List.replicate (n - 2) 1 ++ [2]) = 0 := by
      apply listCap_eq_zero_of_count_two_le_one hbin₀
      have hcnt1 : (List.replicate (n - 2) 1).count 2 = 0 :=
        List.count_eq_zero.mpr fun h ↦ by have := List.eq_of_mem_replicate h; omega
      simp only [List.count_append, hcnt1, List.count_singleton_self]; omega
    rw [tau_def, sigma_eq_listSigma, cap_eq_listCap]
    simp only [π₀, blocks_mkComposition, hcap₀, pow_zero, mul_one, List.count_append,
      List.count_replicate_self, show ([2] : List ℕ).count 1 = 0 by decide, add_zero,
      listSigma_append_two, listSigma_replicate_one, List.sum_replicate, smul_eq_mul, mul_one,
      zero_add, show n - 2 + 1 = n - 1 by omega]
  rw [jointDistLastTwo_def]
  change (∑ π ∈ S2 n, p ^ tau π * q ^ sigma π * y ^ cap π) = _
  rw [← Finset.insert_erase hπ₀_mem, Finset.sum_insert (Finset.notMem_erase _ _), hπ₀_wt]
  congr 1; simp_rw [jointDistLastTwo_def, Finset.mul_sum]
  change (∑ π ∈ (S2 n).erase π₀, p ^ tau π * q ^ sigma π * y ^ cap π) =
    ∑ j ∈ Finset.Icc 2 (n - 2), ∑ π' ∈ S2 (n - j),
      (p * y) ^ (j - 2) * q ^ (n - 1) * (p ^ tau π' * q ^ sigma π' * y ^ cap π')
  rw [← Finset.sum_sigma (Finset.Icc 2 (n - 2)) (fun j ↦ S2 (n - j))
    (fun s ↦ (p * y) ^ (s.1 - 2) * q ^ (n - 1) * (p ^ tau s.2 * q ^ sigma s.2 * y ^ cap s.2))]
  refine (Finset.sum_bij
    (fun (s : (j : ℕ) × Composition (n - j)) hs ↦
      mkComposition (s.2.blocks ++ List.replicate (s.1 - 2) 1 ++ [2])
        (fun b hb ↦ by
          simp only [List.mem_append, List.mem_singleton] at hb
          rcases hb with (hb' | hb1) | rfl
          · exact s.2.blocks_pos hb'
          · rw [List.eq_of_mem_replicate hb1]; omega
          · omega)
        (by
          have hj := Finset.mem_Icc.mp (Finset.mem_sigma.mp hs).1
          simp only [List.sum_append, s.2.blocks_sum, List.sum_replicate, smul_eq_mul, mul_one,
            List.sum_singleton]; omega))
    ?_ ?_ ?_ ?_).symm
  · intro ⟨j, π'⟩ hs
    simp only [Finset.mem_sigma, S2, Finset.mem_filter, mem_binCompositions_iff,
      Finset.mem_Icc] at hs
    obtain ⟨⟨hj2, hjn⟩, hbin', hlast'⟩ := hs
    obtain ⟨l₀, hl₀⟩ := getLast?_eq_some_iff.mp hlast'
    rw [Finset.mem_erase]
    refine ⟨fun heq ↦ ?_, ?_⟩
    · have hbl := congrArg Composition.blocks heq
      simp only [π₀, blocks_mkComposition] at hbl
      have h2mem : 2 ∈ π'.blocks ++ List.replicate (j - 2) 1 :=
        hl₀ ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self 2))
      rw [(append_singleton_inj hbl).1] at h2mem
      have := List.eq_of_mem_replicate h2mem; omega
    · rw [Finset.mem_filter, mem_binCompositions_iff, blocks_mkComposition, getLast?_eq_some_iff]
      refine ⟨fun b hb ↦ ?_, ⟨π'.blocks ++ List.replicate (j - 2) 1, rfl⟩⟩
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with (hb' | hb1) | rfl
      · exact hbin' b hb'
      · exact Or.inl (List.eq_of_mem_replicate hb1)
      · exact Or.inr rfl
  · intro ⟨j₁, π₁⟩ hs₁ ⟨j₂, π₂⟩ hs₂ heq
    simp only [Finset.mem_sigma, S2, Finset.mem_filter, Finset.mem_Icc] at hs₁ hs₂
    obtain ⟨l₁, hl₁⟩ := getLast?_eq_some_iff.mp hs₁.2.2
    obtain ⟨l₂, hl₂⟩ := getLast?_eq_some_iff.mp hs₂.2.2
    have hbl' := (append_singleton_inj
      (by simpa only [blocks_mkComposition] using congrArg Composition.blocks heq)).1
    rw [hl₁, hl₂] at hbl'
    obtain ⟨hl_eq, hr_eq⟩ := append_two_replicate_one_inj hbl'
    have hj_eq : j₁ = j₂ := by omega
    subst hj_eq
    exact Sigma.ext rfl (heq_of_eq (Composition.ext (by rw [hl₁, hl₂, hl_eq])))
  · intro π hπ
    obtain ⟨hne, hπS⟩ := Finset.mem_erase.mp hπ
    obtain ⟨hbin, hlast⟩ := (Finset.mem_filter.mp hπS).imp_left (mem_binCompositions_iff π).mp
    obtain ⟨l, hl⟩ := getLast?_eq_some_iff.mp hlast
    have hl_bin : ∀ b ∈ l, b = 1 ∨ b = 2 := fun b hb ↦ hbin b (hl ▸ List.mem_append_left _ hb)
    have hsum_l : l.sum = n - 2 := by
      have hs := π.blocks_sum; rw [hl, List.sum_append, List.sum_singleton] at hs; omega
    have h2l : 2 ∈ l := by
      by_contra h2not
      exact hne (Composition.ext
        (by rw [hl, eq_replicate_one_of_two_notMem hl_bin h2not, hsum_l]; rfl))
    obtain ⟨l₀, r, hl₀, rfl⟩ := eq_append_two_replicate_one_of_two_mem hl_bin h2l
    have hsum_l₀ : l₀.sum + 2 + r = n - 2 := by
      simp only [List.sum_append, List.sum_singleton, List.sum_replicate, smul_eq_mul,
        mul_one] at hsum_l; omega
    let π' : Composition (n - (r + 2)) := mkComposition (l₀ ++ [2])
      (fun b hb ↦ by
        rcases (List.mem_append.mp hb).elim (hl₀ b) (fun h ↦ Or.inr (List.mem_singleton.mp h))
          with rfl | rfl <;> omega)
      (by rw [List.sum_append, List.sum_singleton]; omega)
    refine ⟨⟨r + 2, π'⟩, ?_, Composition.ext ?_⟩
    · simp only [Finset.mem_sigma, S2, Finset.mem_filter, mem_binCompositions_iff,
        blocks_mkComposition, getLast?_eq_some_iff, π']
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun b hb ↦
        (List.mem_append.mp hb).elim (hl₀ b) (fun h ↦ Or.inr (List.mem_singleton.mp h)),
        ⟨l₀, rfl⟩⟩
    · simp only [blocks_mkComposition, π', hl, show r + 2 - 2 = r by omega]
  · intro ⟨j, π'⟩ hs
    simp only [Finset.mem_sigma, S2, Finset.mem_filter, mem_binCompositions_iff,
      Finset.mem_Icc] at hs
    obtain ⟨⟨hj2, hjn⟩, hbin', hlast'⟩ := hs
    obtain ⟨l₀, hl₀⟩ := getLast?_eq_some_iff.mp hlast'
    have hl₀_bin : ∀ b ∈ l₀, b = 1 ∨ b = 2 := fun b hb ↦
      hbin' b (hl₀ ▸ List.mem_append_left _ hb)
    have h2_mem : 2 ∈ π'.blocks := hl₀ ▸ List.mem_append_right _ (List.mem_singleton_self 2)
    have htau : (π'.blocks ++ List.replicate (j - 2) 1 ++ [2]).count 1 = tau π' + (j - 2) := by
      rw [tau_def, List.count_append, List.count_append, List.count_replicate_self,
        show ([2] : List ℕ).count 1 = 0 by decide, add_zero]
    have hsig : listSigma (π'.blocks ++ List.replicate (j - 2) 1 ++ [2]) =
        sigma π' + (n - 1) := by
      rw [sigma_eq_listSigma, listSigma_append_two, listSigma_append_replicate_one,
        List.sum_append, π'.blocks_sum, List.sum_replicate, smul_eq_mul, mul_one]; omega
    have hcap : listCap (π'.blocks ++ List.replicate (j - 2) 1 ++ [2]) =
        cap π' + (j - 2) := by
      rw [cap_eq_listCap, listCap_append_replicate_one_two hbin' h2_mem (j - 2), hl₀,
        List.append_assoc l₀ [2] [2], show ([2] : List ℕ) ++ [2] = [2, 2] from rfl,
        listCap_append_two_two hl₀_bin]
    change (p * y) ^ (j - 2) * q ^ (n - 1) * (p ^ tau π' * q ^ sigma π' * y ^ cap π') = _
    rw [tau_def (mkComposition _ _ _), sigma_eq_listSigma (mkComposition _ _ _),
      cap_eq_listCap (mkComposition _ _ _), blocks_mkComposition, htau, hsig, hcap]
    simp only [pow_add, mul_pow]; ring

/-! ### Benchmark polynomial $\mathbf{b}_6(y; p, q)$ -/

/-- Explicit polynomial expansion of the joint distribution $\mathbf{b}_6(y; p, q)$ on
$\mathcal{B}_6$ over any commutative semiring `R`. -/
theorem jointDist_six {R : Type*} [CommSemiring R] (y p q : R) :
    jointDist y p q 6 =
      q ^ 9 + p ^ 2 * q ^ 4 * (1 + q ^ 2 + q ^ 4) +
        p ^ 2 * q ^ 5 * y * (1 + q ^ 2 + q * y) +
        p ^ 4 * q * (1 + q + q ^ 2 + q ^ 3 + q ^ 4) + p ^ 6 := by
  have hb1 : jointDist y p q 1 = p := by
    rw [jointDist_eq_add_last y p q (by omega), jointDistLastOne_eq y p q (by omega),
      jointDistLastTwo_one, jointDist_zero, mul_one, add_zero]
  have hb2_2 : jointDistLastTwo y p q 2 = q := by
    rw [jointDistLastTwo_eq y p q (by omega)]; simp
  have hb2 : jointDist y p q 2 = p ^ 2 + q := by
    rw [jointDist_eq_add_last y p q (by omega), jointDistLastOne_eq y p q (by omega), hb2_2, hb1]
    ring
  have hb3_2 : jointDistLastTwo y p q 3 = p * q ^ 2 := by
    rw [jointDistLastTwo_eq y p q (by omega)]; simp
  have hb3 : jointDist y p q 3 = p ^ 3 + p * q + p * q ^ 2 := by
    rw [jointDist_eq_add_last y p q (by omega), jointDistLastOne_eq y p q (by omega), hb3_2, hb2]
    ring
  have hb4_2 : jointDistLastTwo y p q 4 = p ^ 2 * q ^ 3 + q ^ 4 := by
    rw [jointDistLastTwo_eq y p q (by omega)]
    have hI : Finset.Icc (2 : ℕ) 2 = {2} := by decide
    simp only [show 4 - 2 = 2 from rfl, show 4 - 1 = 3 from rfl, hI, Finset.sum_singleton,
      Nat.sub_self, pow_zero, one_mul, hb2_2]; ring
  have hb4 : jointDist y p q 4 =
      p ^ 4 + p ^ 2 * q + p ^ 2 * q ^ 2 + p ^ 2 * q ^ 3 + q ^ 4 := by
    rw [jointDist_eq_add_last y p q (by omega), jointDistLastOne_eq y p q (by omega), hb4_2, hb3]
    ring
  have hb5_2 : jointDistLastTwo y p q 5 = p ^ 3 * q ^ 4 + p * q ^ 6 + p * q ^ 5 * y := by
    rw [jointDistLastTwo_eq y p q (by omega)]
    have hI : Finset.Icc (2 : ℕ) 3 = {2, 3} := by decide
    rw [show 5 - 2 = 3 from rfl, show 5 - 1 = 4 from rfl, hI,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [show 2 - 2 = 0 from rfl, show 5 - 3 = 2 from rfl, show 3 - 2 = 1 from rfl,
      pow_zero, pow_one, one_mul, hb3_2, hb2_2]; ring
  have hb5 : jointDist y p q 5 =
      p ^ 5 + p ^ 3 * q * (1 + q + q ^ 2 + q ^ 3) + p * q ^ 4 + p * q ^ 6 + p * q ^ 5 * y := by
    rw [jointDist_eq_add_last y p q (by omega), jointDistLastOne_eq y p q (by omega), hb5_2, hb4]
    ring
  have hb6_2 : jointDistLastTwo y p q 6 =
      p ^ 4 * q ^ 5 + p ^ 2 * q ^ 8 + q ^ 9 + p ^ 2 * q ^ 7 * y + p ^ 2 * q ^ 6 * y ^ 2 := by
    rw [jointDistLastTwo_eq y p q (by omega)]
    have hI : Finset.Icc (2 : ℕ) 4 = {2, 3, 4} := by decide
    rw [show 6 - 2 = 4 from rfl, show 6 - 1 = 5 from rfl, hI,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [show 2 - 2 = 0 from rfl, show 3 - 2 = 1 from rfl, show 4 - 2 = 2 from rfl,
      show 6 - 3 = 3 from rfl, pow_zero, pow_one, one_mul, hb4_2, hb3_2, hb2_2]; ring
  rw [jointDist_eq_add_last y p q (by omega), jointDistLastOne_eq y p q (by omega),
    show 6 - 1 = 5 from rfl, hb5, hb6_2]; ring

/-- Setting $p = q = 1$ in `jointDist_six` recovers $b_6(y) = 10 + 2 y + y^2$. -/
theorem jointDist_six_one_one {R : Type*} [CommSemiring R] (y : R) :
    jointDist y 1 1 6 = 10 + 2 * y + y ^ 2 := by
  rw [jointDist_six]; ring

end Papers.arxiv_2501_09931

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarosław Grytczuk, Andrzej P. Kisielewicz,
   Krzysztof Przesławski, "Neighborly boxes and strings with jokers; constructions and
   asymptotics", arXiv:2508.20648v1, https://arxiv.org/abs/2508.20648v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20648.Defs

/-!
# Neighborly Boxes and Strings with Jokers: Explicit Construction and Lower Bound

Formalization of the Section 2 block-code construction and Theorem 1 lower bound on $n(d - s, d)$
for positive integers $s, d$ with $d$ even and $2s \le d$, proved under standard Lean axioms.

## Main declarations

- `cylA_definesPartition`: for $s > 1$ and $1 \le k \le s - 1$,
  $\{A_\varepsilon : |\varepsilon| = k\}$ partitions $I^{s-1}$.
- `sliceX_definesPartition`, `sliceX_pairwiseDisjoint`, `card_sliceX_zero`, `card_sliceX_mid`,
  `card_sliceX_self`: slice partition of $I^{d-s}$ and binomial cardinality identities.
- `blockB_definesPartition`, `blockB_pairwiseDisjoint`: partition of $X_k$ into blocks
  $\{B_\varepsilon : |\varepsilon| = k\}$ and global pairwise disjointness of $\{B_\varepsilon\}$.
- `binInner_le_of_mem_blockB`: inner-product comparison $\langle \varepsilon, \gamma \rangle \le
  \langle x, y \rangle$ for $x \in B_\varepsilon$ and $y \in B_\gamma$ in canonical orientation.
- `setAntipode_sliceX`, `setAntipode_blockB`: antipodal symmetry $\overline{X_k} = X_{s-k}$ and
  $\overline{B_\varepsilon} = B_{\bar\varepsilon}$.
- `binPairDiam_blockB_le`: pair diameter upper bound for non-extremal blocks $B_\varepsilon$ and
  $B_\gamma$.
- `blockC_pairwiseDisjoint`, `isKNeighborlyCode_jokerCode`, `card_jokerCode`,
  `neighborlyBoxNumber_sub_ge`: pairwise disjointness of $C_\varepsilon$, $(d - s)$-neighborliness
  and cardinality of $\mathcal{C}$, and Theorem 1 lower bound on $n(d - s, d)$.

## Source correspondence

- Section 2, Lemma 1: `cylA_definesPartition`.
- Section 2, slice partition and Corollary 1: `sliceX_definesPartition`,
  `sliceX_pairwiseDisjoint`, `card_sliceX_zero`, `card_sliceX_mid`, `card_sliceX_self`,
  `blockB_definesPartition`, `blockB_pairwiseDisjoint`.
- Section 2, Lemma 2: `binInner_le_of_mem_blockB`.
- Section 2, Lemma 3: `setAntipode_sliceX`, `setAntipode_blockB`.
- Section 2, Lemma 4: `binPairDiam_blockB_le`.
- Section 2, Lemma 5 and Section 1, Theorem 1: `blockC_pairwiseDisjoint`,
  `isKNeighborlyCode_jokerCode`, `card_jokerCode`, `neighborlyBoxNumber_sub_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_20648

open PaperLib.NeighborlyBox Finset

/-! ### Partition of $I^{s-1}$ by Cylinders $A_\varepsilon$ (Lemma 1) -/

private theorem exists_eq_of_antitone_step {f : ℕ → ℕ} {N v : ℕ}
    (h0 : v ≤ f 0) (hN : f N ≤ v) (hstep : ∀ m < N, f m ≤ f (m + 1) + 1) :
    ∃ m ≤ N, f m = v := by
  induction N with
  | zero => exact ⟨0, le_rfl, le_antisymm hN h0⟩
  | succ N ih =>
    by_cases hv : f N ≤ v
    · obtain ⟨m, hmN, hfm⟩ := ih hv fun m hm ↦ hstep m (Nat.lt_succ_of_lt hm)
      exact ⟨m, hmN.trans (Nat.le_succ N), hfm⟩
    · have hstepN := hstep N (Nat.lt_succ_self N)
      exact ⟨N + 1, le_rfl, by omega⟩

private theorem exists_eq_of_step_le {f : ℕ → ℕ} {N v : ℕ}
    (h0 : f 0 ≤ v) (hN : v ≤ f N) (hstep : ∀ m < N, f (m + 1) ≤ f m + 1) :
    ∃ m ≤ N, f m = v := by
  induction N with
  | zero => exact ⟨0, le_rfl, le_antisymm h0 hN⟩
  | succ N ih =>
    by_cases hv : v ≤ f N
    · obtain ⟨m, hmN, hfm⟩ := ih hv fun m hm ↦ hstep m (Nat.lt_succ_of_lt hm)
      exact ⟨m, hmN.trans (Nat.le_succ N), hfm⟩
    · have hstepN := hstep N (Nat.lt_succ_self N)
      exact ⟨N + 1, le_rfl, by omega⟩

private def flipSuffix {n : ℕ} (x : BinaryWord n) (b : Bool) (m : ℕ) : BinaryWord n :=
  fun r ↦ if r.val < m then x r else b

private theorem binWeight_flipSuffix_zero_true {n : ℕ} (x : BinaryWord n) :
    binWeight (flipSuffix x true 0) = n := by
  simp [binWeight_def, flipSuffix]

private theorem binWeight_flipSuffix_zero_false {n : ℕ} (x : BinaryWord n) :
    binWeight (flipSuffix x false 0) = 0 := by
  simp [binWeight_def, flipSuffix]

private theorem binWeight_flipSuffix_self {n : ℕ} (x : BinaryWord n) (b : Bool) :
    binWeight (flipSuffix x b n) = binWeight x := by
  rw [binWeight_def, binWeight_def]
  congr 1; ext r; simp [flipSuffix]

private theorem binWeight_flipSuffix_true_step {n : ℕ} (x : BinaryWord n) {m : ℕ} (hm : m < n) :
    binWeight (flipSuffix x true m) ≤ binWeight (flipSuffix x true (m + 1)) + 1 := by
  rw [binWeight_def, binWeight_def]
  have hsub : (univ.filter fun r : Fin n ↦ flipSuffix x true m r = true) ⊆
      insert ⟨m, hm⟩ (univ.filter fun r : Fin n ↦ flipSuffix x true (m + 1) r = true) := by
    intro r hr
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff] at hr ⊢
    by_cases hrm : r.val = m
    · exact Or.inl hrm
    · right; have hlt : r.val < m ↔ r.val < m + 1 := by omega
      simpa [flipSuffix, hlt] using hr
  exact (card_le_card hsub).trans (card_insert_le _ _)

private theorem binWeight_flipSuffix_false_step {n : ℕ} (x : BinaryWord n) {m : ℕ}
    (hm : m < n) :
    binWeight (flipSuffix x false (m + 1)) ≤ binWeight (flipSuffix x false m) + 1 := by
  rw [binWeight_def, binWeight_def]
  have hsub : (univ.filter fun r : Fin n ↦ flipSuffix x false (m + 1) r = true) ⊆
      insert ⟨m, hm⟩ (univ.filter fun r : Fin n ↦ flipSuffix x false m r = true) := by
    intro r hr
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff] at hr ⊢
    by_cases hrm : r.val = m
    · exact Or.inl hrm
    · right; have hlt : r.val < m + 1 ↔ r.val < m := by omega
      simpa [flipSuffix, hlt] using hr
  exact (card_le_card hsub).trans (card_insert_le _ _)

private def extendWord {s : ℕ} (u : BinaryWord (s - 1)) (b : Bool) : BinaryWord s :=
  fun j ↦ if h : j.val < s - 1 then u ⟨j.val, h⟩ else b

private theorem binWeight_extendWord_false {s : ℕ} (u : BinaryWord (s - 1)) :
    binWeight (extendWord u false) = binWeight u := by
  rw [binWeight_def, binWeight_def]
  refine card_bij (fun j hj ↦ ⟨j.val, by
    rw [mem_filter] at hj
    have hj' := hj.2
    dsimp only [extendWord] at hj'
    by_contra! hge
    simp only [Nat.not_lt.mpr hge, ↓reduceDIte] at hj'
    cases hj'⟩) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_) (fun r hr ↦ ?_)
  · rw [mem_filter] at hj ⊢
    have hj' := hj.2
    dsimp only [extendWord] at hj'
    refine ⟨mem_univ _, ?_⟩
    by_cases hlt : j.val < s - 1
    · simpa [hlt] using hj'
    · simp [hlt] at hj'
  · exact Fin.ext (congrArg (Fin.val : Fin (s - 1) → ℕ) h)
  · rw [mem_filter] at hr
    refine ⟨⟨r.val, by omega⟩, ?_, Fin.ext rfl⟩
    rw [mem_filter]
    exact ⟨mem_univ _, by simp [extendWord, r.isLt, hr.2]⟩

private theorem binWeight_extendWord_true {s : ℕ} (hs : 1 ≤ s) (u : BinaryWord (s - 1)) :
    binWeight (extendWord u true) = binWeight u + 1 := by
  have hdisj : Disjoint
      (univ.filter fun j : Fin s ↦ extendWord u false j = true)
      ({⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩} : Finset (Fin s)) := by
    rw [disjoint_singleton_right, mem_filter]
    simp [extendWord]
  have heq : (univ.filter fun j : Fin s ↦ extendWord u true j = true) =
      (univ.filter fun j : Fin s ↦ extendWord u false j = true) ∪
        {⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩} := by
    ext j
    rw [mem_union, mem_filter, mem_filter, mem_singleton]
    simp only [mem_univ, true_and, extendWord, Fin.ext_iff]
    by_cases hlt : j.val < s - 1
    · have hne : j.val ≠ s - 1 := by omega
      simp [hlt, hne]
    · have heq' : j.val = s - 1 := by omega
      simp [heq']
  rw [binWeight_def, heq, card_union_of_disjoint hdisj, card_singleton, ← binWeight_def,
    binWeight_extendWord_false]

private theorem transitionIdx_extendWord_flipSuffix_le {s : ℕ} (x : BinaryWord (s - 1))
    (b : Bool) (m : ℕ) :
    transitionIdx (extendWord (flipSuffix x b m) b) ≤ m := by
  rw [transitionIdx_def, Finset.sup_le_iff]
  intro r hr
  have hne := (mem_filter.mp hr).2
  by_contra! hgt
  have hval : ∀ j : Fin s, m ≤ j.val → extendWord (flipSuffix x b m) b j = b := by
    intro j hj
    dsimp only [extendWord]
    split_ifs <;> simp [flipSuffix, Nat.not_lt.mpr hj]
  exact hne ((hval ⟨r.val, Nat.lt_of_lt_pred r.isLt⟩ (by dsimp; omega)).trans
    (hval ⟨r.val + 1, Nat.add_lt_of_lt_sub r.isLt⟩ (by dsimp; omega)).symm)

private theorem cylA_disjoint_of_binWeight_eq {s : ℕ} {ε γ : BinaryWord s}
    (hεα : ε ≠ alphaWord s) (hεω : ε ≠ omegaWord s)
    (hγα : γ ≠ alphaWord s) (hγω : γ ≠ omegaWord s)
    (hw : binWeight ε = binWeight γ) (hne : ε ≠ γ) :
    Disjoint (cylA ε) (cylA γ) := by
  let D := univ.filter fun i : Fin s ↦ ε i ≠ γ i
  have hDne : D.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  let i₀ := D.min' hDne
  have hi₀_ne : ε i₀ ≠ γ i₀ := (mem_filter.mp (D.min'_mem hDne)).2
  have hi₀_min : ∀ j : Fin s, j.val < i₀.val → ε j = γ j := fun j hj ↦ by
    by_contra hje
    exact Nat.not_le_of_gt hj (D.min'_le j (mem_filter.mpr ⟨mem_univ j, hje⟩))
  have hlt_false : ∀ {α₁ α₂ : BinaryWord s},
      α₁ ≠ alphaWord s → α₁ ≠ omegaWord s → binWeight α₁ = binWeight α₂ →
      α₁ i₀ = false → α₁ i₀ ≠ α₂ i₀ → (∀ j : Fin s, j.val < i₀.val → α₁ j = α₂ j) →
      i₀.val < transitionIdx α₁ := by
    intro α₁ α₂ h1α h1ω hw12 hval hdiff hmin
    by_contra! hle
    have htail := ((eq_transitionIdx_iff h1α h1ω
      (transitionIdx_pos h1α h1ω) (transitionIdx_le α₁)).mp rfl).2
    have hconst : ∀ m : Fin s, i₀.val ≤ m.val → α₁ m = false := fun m hm ↦
      ((htail m (hle.trans hm)).trans (htail i₀ hle).symm).trans hval
    have h2 : α₂ i₀ = true := by cases h' : α₂ i₀ <;> simp_all
    have hsub : insert i₀ (univ.filter fun m : Fin s ↦ α₁ m = true) ⊆
        univ.filter fun m : Fin s ↦ α₂ m = true := by
      intro m hm
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hm ⊢
      rcases hm with rfl | hm1
      · exact h2
      · have hlt : m.val < i₀.val := by
          by_contra! hmge
          have := hconst m hmge
          rw [hm1] at this; cases this
        exact (hmin m hlt).symm.trans hm1
    have hnot : i₀ ∉ univ.filter fun m : Fin s ↦ α₁ m = true := by simp [hval]
    have hlt_card : binWeight α₁ < binWeight α₂ := by
      rw [binWeight_def, binWeight_def]
      calc #(univ.filter fun m : Fin s ↦ α₁ m = true)
          < #(insert i₀ (univ.filter fun m : Fin s ↦ α₁ m = true)) := by
            rw [card_insert_of_notMem hnot]; omega
        _ ≤ #(univ.filter fun m : Fin s ↦ α₂ m = true) := card_le_card hsub
    omega
  have hlt_trans : ∀ {α₁ α₂ : BinaryWord s},
      α₁ ≠ alphaWord s → α₁ ≠ omegaWord s → binWeight α₁ = binWeight α₂ →
      α₁ i₀ ≠ α₂ i₀ → (∀ j : Fin s, j.val < i₀.val → α₁ j = α₂ j) →
      i₀.val < transitionIdx α₁ := by
    intro α₁ α₂ h1α h1ω hw12 hdiff hmin
    cases hval : α₁ i₀
    · exact hlt_false h1α h1ω hw12 hval hdiff hmin
    · rw [← transitionIdx_binAntipode]
      exact hlt_false (α₁ := binAntipode α₁) (α₂ := binAntipode α₂)
        (fun h ↦ h1ω (by rw [← binAntipode_inj, binAntipode_omegaWord, h]))
        (fun h ↦ h1α (by rw [← binAntipode_inj, binAntipode_alphaWord, h]))
        (by simp [binWeight_binAntipode, hw12])
        (by simp [hval]) (by simpa [binAntipode_apply] using hdiff)
        (fun j hj ↦ by simp [hmin j hj])
  have hiε := hlt_trans hεα hεω hw hi₀_ne hi₀_min
  have hiγ := hlt_trans hγα hγω hw.symm hi₀_ne.symm (fun j hj ↦ (hi₀_min j hj).symm)
  have hi₀_lt : i₀.val < s - 1 := hiε.trans_le (transitionIdx_le ε)
  rw [disjoint_left]
  intro y hyε hyγ
  rw [mem_cylA] at hyε hyγ
  exact hi₀_ne ((hyε ⟨i₀.val, hi₀_lt⟩ hiε).symm.trans (hyγ ⟨i₀.val, hi₀_lt⟩ hiγ))

/-- **Lemma 1**: for $s > 1$ and $k \in \{1, \ldots, s - 1\}$, the cylinder
family $\{A_\varepsilon : |\varepsilon| = k\}$ defines a partition of $I^{s-1}$. -/
theorem cylA_definesPartition {s k : ℕ} (hs : 1 < s) (hk1 : 1 ≤ k) (hks : k ≤ s - 1) :
    DefinesPartition (Finset.univ.filter fun ε : BinaryWord s ↦ binWeight ε = k)
      (cylA (s := s)) (Finset.univ : Finset (BinaryWord (s - 1))) := by
  have hs1 : 1 ≤ s := hs.le
  rw [definesPartition_iff]
  refine ⟨fun _ _ ↦ subset_univ _, fun x _ ↦ ?_, fun ε hε γ hγ hne ↦ ?_⟩
  · by_cases hlt : binWeight x < k
    · obtain ⟨m, _, hwm⟩ := exists_eq_of_antitone_step
        (f := fun m ↦ binWeight (flipSuffix x true m)) (N := s - 1) (v := k - 1)
        (by rw [binWeight_flipSuffix_zero_true]; omega)
        (by rw [binWeight_flipSuffix_self]; omega)
        (fun m hm' ↦ binWeight_flipSuffix_true_step x hm')
      let ε := extendWord (flipSuffix x true m) true
      have hwε : binWeight ε = k := by rw [binWeight_extendWord_true hs1, hwm]; omega
      refine ⟨ε, mem_filter.mpr ⟨mem_univ _, hwε⟩, mem_cylA.mpr fun r hr ↦ ?_⟩
      have hrm : r.val < m := hr.trans_le (transitionIdx_extendWord_flipSuffix_le x true m)
      simp [ε, extendWord, r.isLt, flipSuffix, hrm]
    · have hle : k ≤ binWeight x := Nat.le_of_not_lt hlt
      obtain ⟨m, _, hwm⟩ := exists_eq_of_step_le
        (f := fun m ↦ binWeight (flipSuffix x false m)) (N := s - 1) (v := k)
        (by rw [binWeight_flipSuffix_zero_false]; omega)
        (by rw [binWeight_flipSuffix_self]; exact hle)
        (fun m hm' ↦ binWeight_flipSuffix_false_step x hm')
      let ε := extendWord (flipSuffix x false m) false
      have hwε : binWeight ε = k := by rw [binWeight_extendWord_false, hwm]
      refine ⟨ε, mem_filter.mpr ⟨mem_univ _, hwε⟩, mem_cylA.mpr fun r hr ↦ ?_⟩
      have hrm : r.val < m := hr.trans_le (transitionIdx_extendWord_flipSuffix_le x false m)
      simp [ε, extendWord, r.isLt, flipSuffix, hrm]
  · have hεw := (mem_filter.mp hε).2
    have hγw := (mem_filter.mp hγ).2
    have hε' := (mem_sdiff_alpha_omega_iff hs1 ε).mpr ⟨by omega, by omega⟩
    have hγ' := (mem_sdiff_alpha_omega_iff hs1 γ).mpr ⟨by omega, by omega⟩
    exact cylA_disjoint_of_binWeight_eq hε'.1 hε'.2 hγ'.1 hγ'.2 (hεw.trans hγw.symm) hne

/-! ### Weight Slices $X_k$, Blocks $B_\varepsilon$, and Corollary 1 -/

private theorem eq_alphaWord_of_binWeight_eq_zero {s : ℕ} {ε : BinaryWord s}
    (h : binWeight ε = 0) : ε = alphaWord s := by
  funext i
  by_contra hi
  have hmem : i ∈ univ.filter fun j : Fin s ↦ ε j = true := by simp_all [alphaWord_apply]
  have hpos : 0 < binWeight ε := by rw [binWeight_def, card_pos]; exact ⟨i, hmem⟩
  omega

private theorem eq_omegaWord_of_binWeight_eq_self {s : ℕ} {ε : BinaryWord s}
    (h : binWeight ε = s) : ε = omegaWord s := by
  rw [← binAntipode_inj, binAntipode_omegaWord]
  exact eq_alphaWord_of_binWeight_eq_zero (by rw [binWeight_binAntipode, h, Nat.sub_self])

/-- The weight slices $\{X_0, \ldots, X_s\}$ form a partition of $I^{d-s}$ whenever $s \ge 1$ and
$2s \le d$. -/
theorem sliceX_definesPartition {d s : ℕ} (hs : 1 ≤ s) (hds : 2 * s ≤ d) :
    DefinesPartition (Finset.Icc 0 s) (sliceX d s)
      (Finset.univ : Finset (BinaryWord (d - s))) := by
  have hs_half : s ≤ d / 2 := by omega
  rw [definesPartition_iff]
  refine ⟨fun _ _ ↦ subset_univ _, fun x _ ↦ ?_, fun k₁ hk₁ k₂ hk₂ hne ↦ ?_⟩
  · by_cases h0 : binWeight x ≤ d / 2 - s
    · exact ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le s⟩, mem_sliceX_zero.mpr h0⟩
    · by_cases hs' : d / 2 ≤ binWeight x
      · exact ⟨s, mem_Icc.mpr ⟨Nat.zero_le s, le_rfl⟩, (mem_sliceX_self hs).mpr hs'⟩
      · have hk_pos : 0 < binWeight x - (d / 2 - s) := by omega
        have hk_lt : binWeight x - (d / 2 - s) < s := by omega
        refine ⟨binWeight x - (d / 2 - s), mem_Icc.mpr ⟨Nat.zero_le _, hk_lt.le⟩, ?_⟩
        rw [mem_sliceX_mid hk_pos hk_lt]
        omega
  · rw [mem_Icc] at hk₁ hk₂
    rw [disjoint_left]
    intro x hx₁ hx₂
    have hweight : ∀ {k : ℕ}, k ≤ s → x ∈ sliceX d s k →
        (k = 0 ∧ binWeight x ≤ d / 2 - s) ∨
        (0 < k ∧ k < s ∧ binWeight x = d / 2 - s + k) ∨
        (k = s ∧ d / 2 ≤ binWeight x) := by
      intro k hks hxk
      by_cases hk0 : k = 0
      · rw [hk0] at hxk; exact Or.inl ⟨hk0, mem_sliceX_zero.mp hxk⟩
      · by_cases hklt : k < s
        · exact Or.inr (Or.inl ⟨Nat.pos_of_ne_zero hk0, hklt,
            (mem_sliceX_mid (Nat.pos_of_ne_zero hk0) hklt).mp hxk⟩)
        · have hkeq : k = s := by omega
          rw [hkeq] at hxk
          exact Or.inr (Or.inr ⟨hkeq, (mem_sliceX_self hs).mp hxk⟩)
    rcases hweight hk₁.2 hx₁ with ⟨rfl, h1⟩ | ⟨hk10, hk1s, h1⟩ | ⟨rfl, h1⟩ <;>
      rcases hweight hk₂.2 hx₂ with ⟨rfl, h2⟩ | ⟨hk20, hk2s, h2⟩ | ⟨rfl, h2⟩ <;>
      omega

/-- The weight slices $X_k$ for $k \in \{0, \ldots, s\}$ are pairwise disjoint whenever $s \ge 1$
and $2s \le d$. -/
theorem sliceX_pairwiseDisjoint {d s : ℕ} (hs : 1 ≤ s) (hds : 2 * s ≤ d) :
    (Finset.Icc 0 s : Set ℕ).PairwiseDisjoint (sliceX d s) :=
  (sliceX_definesPartition hs hds).pairwiseDisjoint

/-- Cardinality of the bottom slice $X_0$: $|X_0| = \sum_{i=0}^{\lfloor d/2 \rfloor - s}
\binom{d-s}{i}$. -/
theorem card_sliceX_zero (d s : ℕ) :
    #(sliceX d s 0) = ∑ i ∈ Finset.Icc 0 (d / 2 - s), (d - s).choose i := by
  have hmap : ∀ x ∈ sliceX d s 0, binWeight x ∈ Finset.Icc 0 (d / 2 - s) := fun x hx ↦
    mem_Icc.mpr ⟨Nat.zero_le _, mem_sliceX_zero.mp hx⟩
  rw [card_eq_sum_card_fiberwise hmap]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_Icc] at hi
  rw [← card_filter_binWeight_eq (d - s) i]
  congr 1; ext x
  simp only [mem_filter, mem_univ, true_and, mem_sliceX_zero]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.symm ▸ hi.2, h⟩⟩

/-- Cardinality of an intermediate slice $X_k$ for $0 < k < s$:
$|X_k| = \binom{d-s}{\lfloor d/2 \rfloor - s + k}$. -/
theorem card_sliceX_mid {d s k : ℕ} (hk0 : 0 < k) (hks : k < s) :
    #(sliceX d s k) = (d - s).choose (d / 2 - s + k) := by
  rw [sliceX_of_pos_of_lt d s hk0 hks, card_filter_binWeight_eq]

/-- Cardinality of the top slice $X_s$ for $s \ge 1$:
$|X_s| = \sum_{i=\lfloor d/2 \rfloor}^{d-s} \binom{d-s}{i}$. -/
theorem card_sliceX_self (d : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    #(sliceX d s s) = ∑ i ∈ Finset.Icc (d / 2) (d - s), (d - s).choose i := by
  have hmap : ∀ x ∈ sliceX d s s, binWeight x ∈ Finset.Icc (d / 2) (d - s) := fun x hx ↦
    mem_Icc.mpr ⟨(mem_sliceX_self hs).mp hx, binWeight_le x⟩
  rw [card_eq_sum_card_fiberwise hmap]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_Icc] at hi
  rw [← card_filter_binWeight_eq (d - s) i]
  congr 1; ext x
  simp only [mem_filter, mem_univ, true_and, mem_sliceX_self hs]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.symm ▸ hi.1, h⟩⟩

/-- **Corollary 1**: for $k \in \{1, \ldots, s - 1\}$, the blocks
$\{B_\varepsilon : |\varepsilon| = k\}$ define a partition of $X_k$. -/
theorem blockB_definesPartition (d : ℕ) {s k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s - 1) :
    DefinesPartition (Finset.univ.filter fun ε : BinaryWord s ↦ binWeight ε = k)
      (blockB d s) (sliceX d s k) := by
  have hs : 1 < s := by omega
  have hs1 : 1 ≤ s := hs.le
  have hA := cylA_definesPartition hs hk1 hks
  rw [definesPartition_iff] at hA ⊢
  refine ⟨fun ε hε ↦ ?_, fun x hx ↦ ?_, fun ε hε γ hγ hne ↦ ?_⟩
  · have hεk := (mem_filter.mp hε).2
    have hε' := (mem_sdiff_alpha_omega_iff hs1 ε).mpr ⟨by omega, by omega⟩
    rw [blockB_of_ne d hε'.1 hε'.2, hεk]
    exact filter_subset _ _
  · obtain ⟨ε, hε, hmem⟩ := hA.2.1 (suffixWord x) (mem_univ _)
    have hεk := (mem_filter.mp hε).2
    have hε' := (mem_sdiff_alpha_omega_iff hs1 ε).mpr ⟨by omega, by omega⟩
    refine ⟨ε, hε, (mem_blockB_of_ne hε'.1 hε'.2).mpr ⟨?_, hmem⟩⟩
    rwa [hεk]
  · have hεk := (mem_filter.mp hε).2
    have hγk := (mem_filter.mp hγ).2
    have hε' := (mem_sdiff_alpha_omega_iff hs1 ε).mpr ⟨by omega, by omega⟩
    have hγ' := (mem_sdiff_alpha_omega_iff hs1 γ).mpr ⟨by omega, by omega⟩
    rw [disjoint_left]
    intro x hxε hxγ
    rw [mem_blockB_of_ne hε'.1 hε'.2] at hxε
    rw [mem_blockB_of_ne hγ'.1 hγ'.2] at hxγ
    exact Finset.disjoint_left.mp (hA.2.2 ε hε γ hγ hne) hxε.2 hxγ.2

/-- The blocks $B_\varepsilon$ for $\varepsilon \in I^s$ are pairwise disjoint whenever $s \ge 1$
and $2s \le d$. -/
theorem blockB_pairwiseDisjoint {d s : ℕ} (hs : 1 ≤ s) (hds : 2 * s ≤ d) :
    ((Finset.univ : Finset (BinaryWord s)) : Set (BinaryWord s)).PairwiseDisjoint
      (blockB d s) := by
  intro ε _ γ _ hne
  by_cases hw : binWeight ε = binWeight γ
  · rcases eq_or_lt_of_le (Nat.zero_le (binWeight ε)) with h0 | hk1
    · exact absurd ((eq_alphaWord_of_binWeight_eq_zero h0.symm).trans
        (eq_alphaWord_of_binWeight_eq_zero (hw.symm.trans h0.symm)).symm) hne
    · rcases eq_or_lt_of_le (binWeight_le ε) with hself | hks
      · exact absurd ((eq_omegaWord_of_binWeight_eq_self hself).trans
          (eq_omegaWord_of_binWeight_eq_self (hw.symm.trans hself)).symm) hne
      · have hpart := (blockB_definesPartition d hk1 (by omega : binWeight ε ≤ s - 1)).2.2
        exact hpart ε (mem_filter.mpr ⟨mem_univ _, rfl⟩)
          γ (mem_filter.mpr ⟨mem_univ _, hw.symm⟩) hne
  · have hslice := sliceX_pairwiseDisjoint hs hds
      (mem_Icc.mpr ⟨Nat.zero_le _, binWeight_le ε⟩)
      (mem_Icc.mpr ⟨Nat.zero_le _, binWeight_le γ⟩) hw
    exact hslice.mono (blockB_subset_sliceX d s ε) (blockB_subset_sliceX d s γ)

/-! ### Inner Product Comparison, Antipodal Symmetry, and Block Diameters (Lemmas 2–4) -/

/-- **Lemma 2**: for non-extremal $\varepsilon, \gamma \in I^s \setminus
\{\alpha, \omega\}$ with $\varepsilon_s = 0$ and either $\gamma_s = 0$ or $t(\varepsilon) \le
t(\gamma)$, every $x \in B_\varepsilon$ and $y \in B_\gamma$ satisfy
$\langle \varepsilon, \gamma \rangle \le \langle x, y \rangle$. -/
theorem binInner_le_of_mem_blockB {d s : ℕ} (hs : 1 ≤ s) (hds : 2 * s ≤ d + 1)
    {ε γ : BinaryWord s} (hεα : ε ≠ alphaWord s) (hεω : ε ≠ omegaWord s)
    (hγα : γ ≠ alphaWord s) (hγω : γ ≠ omegaWord s)
    (hεs : ε ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = false)
    (hcase : γ ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = false ∨ transitionIdx ε ≤ transitionIdx γ)
    {x y : BinaryWord (d - s)} (hx : x ∈ blockB d s ε) (hy : y ∈ blockB d s γ) :
    binInner ε γ ≤ binInner x y := by
  have hxA : suffixWord x ∈ cylA ε := ((mem_blockB_of_ne hεα hεω).mp hx).2
  have hyA : suffixWord y ∈ cylA γ := ((mem_blockB_of_ne hγα hγω).mp hy).2
  rw [mem_cylA] at hxA hyA
  have htε1 := transitionIdx_pos hεα hεω
  have htεs := transitionIdx_le ε
  have htγ1 := transitionIdx_pos hγα hγω
  have htγs := transitionIdx_le γ
  have hs_sub : 0 < s - 1 := by omega
  have htailε := ((eq_transitionIdx_iff hεα hεω htε1 htεs).mp rfl).2
  have hmem_lt : ∀ m : Fin s, ε m = true → γ m = true →
      m.val < transitionIdx ε ∧ m.val < transitionIdx γ := by
    intro m hmε hmγ
    have hm_lt_ε : m.val < transitionIdx ε := by
      by_contra! hmge
      have hfalse := (htailε m hmge).trans hεs
      rw [hmε] at hfalse; cases hfalse
    refine ⟨hm_lt_ε, ?_⟩
    rcases hcase with hγs | htle
    · have htailγ := ((eq_transitionIdx_iff hγα hγω htγ1 htγs).mp rfl).2
      by_contra! hmge
      have hfalse := (htailγ m hmge).trans hγs
      rw [hmγ] at hfalse; cases hfalse
    · exact hm_lt_ε.trans_le htle
  have hinner_suf : binInner ε γ ≤ binInner (suffixWord x) (suffixWord y) := by
    rw [binInner_def, binInner_def]
    refine card_le_card_of_injOn
      (fun m : Fin s ↦ if h : m.val < s - 1 then ⟨m.val, h⟩ else ⟨0, hs_sub⟩)
      (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_)
    · simp only [mem_coe, mem_filter, mem_univ, true_and] at hm ⊢
      obtain ⟨hmε, hmγ⟩ := hm
      obtain ⟨h1, h2⟩ := hmem_lt m hmε hmγ
      have hlt : m.val < s - 1 := h1.trans_le htεs
      simp only [hlt, ↓reduceDIte]
      exact ⟨(hxA ⟨m.val, hlt⟩ h1).trans hmε, (hyA ⟨m.val, hlt⟩ h2).trans hmγ⟩
    · simp only [mem_coe, mem_filter, mem_univ, true_and] at hm₁ hm₂
      have hlt₁ : m₁.val < s - 1 := (hmem_lt m₁ hm₁.1 hm₁.2).1.trans_le htεs
      have hlt₂ : m₂.val < s - 1 := (hmem_lt m₂ hm₂.1 hm₂.2).1.trans_le htεs
      simp only [hlt₁, hlt₂, ↓reduceDIte] at h
      exact Fin.ext (congrArg (Fin.val : Fin (s - 1) → ℕ) h)
  exact hinner_suf.trans (binInner_suffixWord_le hds x y)

/-- Antipodal symmetry for weight slices: $\overline{X_k} = X_{s-k}$ for $0 \le k \le s$ when
$d$ is even, $s \ge 1$, and $2s \le d$. -/
theorem setAntipode_sliceX {d s k : ℕ} (hd : Even d) (hs : 1 ≤ s) (hds : 2 * s ≤ d)
    (hk : k ≤ s) : setAntipode (sliceX d s k) = sliceX d s (s - k) := by
  obtain ⟨m, rfl⟩ := hd
  have hsm : s ≤ m := by omega
  ext x
  rw [mem_setAntipode]
  have hw := binWeight_binAntipode x
  have hwx : binWeight x ≤ m + m - s := binWeight_le x
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
  · simp only [Nat.sub_zero, mem_sliceX_zero, mem_sliceX_self hs]; omega
  · rcases eq_or_lt_of_le hk with rfl | hks
    · simp only [Nat.sub_self, mem_sliceX_self hs, mem_sliceX_zero]; omega
    · rw [mem_sliceX_mid hk0 hks, mem_sliceX_mid (by omega) (by omega)]; omega

/-- **Lemma 3**: for $d$ even, $s \ge 1$, $2s \le d$, and every
$\varepsilon \in I^s$, $\overline{B_\varepsilon} = B_{\bar\varepsilon}$. -/
theorem setAntipode_blockB {d s : ℕ} (hd : Even d) (hs : 1 ≤ s) (hds : 2 * s ≤ d)
    (ε : BinaryWord s) : setAntipode (blockB d s ε) = blockB d s (binAntipode ε) := by
  by_cases hα : ε = alphaWord s
  · subst hα
    rw [blockB_alpha, binAntipode_alphaWord, blockB_omega d hs,
      setAntipode_sliceX hd hs hds (Nat.zero_le s)]
    simp
  · by_cases hω : ε = omegaWord s
    · subst hω
      rw [blockB_omega d hs, binAntipode_omegaWord, blockB_alpha,
        setAntipode_sliceX hd hs hds le_rfl, Nat.sub_self]
    · have hα' : binAntipode ε ≠ alphaWord s := fun h ↦
        hω (by rw [← binAntipode_inj, binAntipode_omegaWord, h])
      have hω' : binAntipode ε ≠ omegaWord s := fun h ↦
        hα (by rw [← binAntipode_inj, binAntipode_alphaWord, h])
      ext x
      rw [mem_setAntipode, mem_blockB_of_ne hα hω, mem_blockB_of_ne hα' hω']
      have hslice : binAntipode x ∈ sliceX d s (binWeight ε) ↔
          x ∈ sliceX d s (binWeight (binAntipode ε)) := by
        rw [← mem_setAntipode, setAntipode_sliceX hd hs hds (binWeight_le ε),
          binWeight_binAntipode]
      have hcyl : suffixWord (binAntipode x) ∈ cylA ε ↔
          suffixWord x ∈ cylA (binAntipode ε) := by
        rw [suffixWord_binAntipode (by omega), ← mem_setAntipode, setAntipode_cylA]
      exact and_congr hslice hcyl

private theorem binPairDiam_blockB_le_of_hyp {d s : ℕ} (hd : Even d) (hs : 1 ≤ s)
    (hds : 2 * s ≤ d) {ε γ : BinaryWord s} (hεα : ε ≠ alphaWord s) (hεω : ε ≠ omegaWord s)
    (hγα : γ ≠ alphaWord s) (hγω : γ ≠ omegaWord s)
    (hεs : ε ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = false)
    (hcase : γ ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = false ∨ transitionIdx ε ≤ transitionIdx γ) :
    binPairDiam (blockB d s ε) (blockB d s γ) ≤
      min (d - s - binInner ε γ) (d - s - binInner (binAntipode ε) (binAntipode γ)) := by
  obtain ⟨m, rfl⟩ := hd
  have hsm : s ≤ m := by omega
  rw [binPairDiam_le_iff]
  intro x hx y hy
  have hεw := (mem_sdiff_alpha_omega_iff hs ε).mp ⟨hεα, hεω⟩
  have hγw := (mem_sdiff_alpha_omega_iff hs γ).mp ⟨hγα, hγω⟩
  have hwx : binWeight x = (m + m) / 2 - s + binWeight ε :=
    (mem_sliceX_mid hεw.1 (by omega)).mp (blockB_subset_sliceX _ _ _ hx)
  have hwy : binWeight y = (m + m) / 2 - s + binWeight γ :=
    (mem_sliceX_mid hγw.1 (by omega)).mp (blockB_subset_sliceX _ _ _ hy)
  have hdist := hammingDist_eq_binWeight_add_sub_two_mul_binInner x y
  have hanti := binInner_binAntipode_add ε γ
  have hinner := binInner_le_of_mem_blockB hs (by omega) hεα hεω hγα hγω hεs hcase hx hy
  have hi1 : binInner ε γ ≤ s := (binInner_le_binWeight_left ε γ).trans (binWeight_le ε)
  have hi2 : binInner (binAntipode ε) (binAntipode γ) ≤ s :=
    (binInner_le_binWeight_left _ _).trans (binWeight_le _)
  rw [le_min_iff]
  omega

/-- **Lemma 4**: for non-extremal $\varepsilon, \gamma \in I^s \setminus
\{\alpha, \omega\}$,
$\mathrm{diam}(B_\varepsilon, B_\gamma) \le \min\{d - s - \langle \varepsilon, \gamma \rangle,
d - s - \langle \bar\varepsilon, \bar\gamma \rangle\}$. -/
theorem binPairDiam_blockB_le {d s : ℕ} (hd : Even d) (hs : 1 ≤ s) (hds : 2 * s ≤ d)
    {ε γ : BinaryWord s} (hεα : ε ≠ alphaWord s) (hεω : ε ≠ omegaWord s)
    (hγα : γ ≠ alphaWord s) (hγω : γ ≠ omegaWord s) :
    binPairDiam (blockB d s ε) (blockB d s γ) ≤
      min (d - s - binInner ε γ) (d - s - binInner (binAntipode ε) (binAntipode γ)) := by
  have hanti_ne : ∀ {α : BinaryWord s}, α ≠ alphaWord s → α ≠ omegaWord s →
      binAntipode α ≠ alphaWord s ∧ binAntipode α ≠ omegaWord s := fun hα hω ↦
    ⟨fun h ↦ hω (by rw [← binAntipode_inj, binAntipode_omegaWord, h]),
     fun h ↦ hα (by rw [← binAntipode_inj, binAntipode_alphaWord, h])⟩
  obtain ⟨hε'α, hε'ω⟩ := hanti_ne hεα hεω
  obtain ⟨hγ'α, hγ'ω⟩ := hanti_ne hγα hγω
  cases hεl : ε ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ <;>
    cases hγl : γ ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  · exact binPairDiam_blockB_le_of_hyp hd hs hds hεα hεω hγα hγω hεl (Or.inl hγl)
  · rcases le_total (transitionIdx ε) (transitionIdx γ) with hle | hle
    · exact binPairDiam_blockB_le_of_hyp hd hs hds hεα hεω hγα hγω hεl (Or.inr hle)
    · have hbase := binPairDiam_blockB_le_of_hyp hd hs hds hγ'α hγ'ω hε'α hε'ω
        (by simp [hγl]) (Or.inr (by simpa using hle))
      rw [← binPairDiam_setAntipode, setAntipode_blockB hd hs hds ε,
        setAntipode_blockB hd hs hds γ, binPairDiam_comm]
      simpa [binInner_comm, min_comm] using hbase
  · rcases le_total (transitionIdx γ) (transitionIdx ε) with hle | hle
    · have hbase := binPairDiam_blockB_le_of_hyp hd hs hds hγα hγω hεα hεω hγl (Or.inr hle)
      rw [binPairDiam_comm]
      simpa [binInner_comm] using hbase
    · have hbase := binPairDiam_blockB_le_of_hyp hd hs hds hε'α hε'ω hγ'α hγ'ω
        (by simp [hεl]) (Or.inr (by simpa using hle))
      rw [← binPairDiam_setAntipode, setAntipode_blockB hd hs hds ε,
        setAntipode_blockB hd hs hds γ]
      simpa [min_comm] using hbase
  · have hbase := binPairDiam_blockB_le_of_hyp hd hs hds hε'α hε'ω hγ'α hγ'ω
      (by simp [hεl]) (Or.inl (by simp [hγl]))
    rw [← binPairDiam_setAntipode, setAntipode_blockB hd hs hds ε,
      setAntipode_blockB hd hs hds γ]
    simpa [min_comm] using hbase

/-! ### Pairwise Disjointness, Neighborliness, Cardinality, and Theorem 1 -/

/-- The ternary blocks $C_\varepsilon = B_\varepsilon \times \ast^\varepsilon$ are pairwise
disjoint for $\varepsilon \in I^s$ whenever $s \ge 1$ and $2s \le d$. -/
theorem blockC_pairwiseDisjoint {d s : ℕ} (hs : 1 ≤ s) (hds : 2 * s ≤ d) :
    ((Finset.univ : Finset (BinaryWord s)) : Set (BinaryWord s)).PairwiseDisjoint
      (blockC d s) := by
  intro ε _ γ _ hne
  change Disjoint (blockC d s ε) (blockC d s γ)
  rw [disjoint_left]
  intro u huε huγ
  rw [mem_blockC] at huε huγ
  rcases huε with ⟨x, hx, w₁, _, rfl⟩
  rcases huγ with ⟨y, hy, w₂, _, hxy⟩
  obtain ⟨rfl, _⟩ := appendCodeWord_injective (by omega) hxy
  exact Finset.disjoint_left.mp
    (blockB_pairwiseDisjoint hs hds (mem_univ ε) (mem_univ γ) hne) hx hy

private theorem binInner_alphaWord_left {s : ℕ} (γ : BinaryWord s) :
    binInner (alphaWord s) γ = 0 := by
  simp [binInner_def, alphaWord_apply]

private theorem binInner_omegaWord_left {s : ℕ} (γ : BinaryWord s) :
    binInner (omegaWord s) γ = binWeight γ := by
  simp [binInner_def, binWeight_def, omegaWord_apply]

private theorem binPairDiam_omega_le {d s : ℕ} (hd : Even d) (hs : 1 ≤ s) (hds : 2 * s ≤ d)
    {γ : BinaryWord s} (hγα : γ ≠ alphaWord s) :
    binPairDiam (blockB d s (omegaWord s)) (blockB d s γ) ≤ d - s - binWeight γ := by
  rw [← binPairDiam_setAntipode, setAntipode_blockB hd hs hds (omegaWord s),
    setAntipode_blockB hd hs hds γ, binAntipode_omegaWord, binPairDiam_le_iff]
  intro x hx y hy
  rw [blockB_alpha, mem_sliceX_zero] at hx
  have hy_slice : y ∈ sliceX d s (binWeight (binAntipode γ)) :=
    blockB_subset_sliceX d s (binAntipode γ) hy
  have hlt_s : binWeight (binAntipode γ) < s := by
    by_contra! hge
    have heq : binWeight (binAntipode γ) = s := le_antisymm (binWeight_le _) hge
    have hw0 : binWeight γ = 0 := by rw [binWeight_binAntipode] at heq; omega
    exact hγα (eq_alphaWord_of_binWeight_eq_zero hw0)
  have hwy : binWeight y ≤ d / 2 - s + (s - binWeight γ) := by
    rw [← binWeight_binAntipode]
    rcases eq_or_lt_of_le (Nat.zero_le (binWeight (binAntipode γ))) with h0 | hk0
    · rw [← h0] at hy_slice ⊢
      exact (mem_sliceX_zero.mp hy_slice).trans (Nat.le_add_right _ _)
    · rw [mem_sliceX_mid hk0 hlt_s] at hy_slice
      exact hy_slice.le
  have hdist : hammingDist x y ≤ binWeight x + binWeight y := by
    have h := hammingDist_eq_binWeight_add_sub_two_mul_binInner x y
    omega
  obtain ⟨m, rfl⟩ := hd
  have hwg : binWeight γ ≤ s := binWeight_le γ
  omega

private theorem pairDiam_blockC_le_sub {d s : ℕ} (hd : Even d) (hs : 1 ≤ s) (hds : 2 * s ≤ d)
    (ε γ : BinaryWord s) : pairDiam (blockC d s ε) (blockC d s γ) ≤ d - s := by
  have hsd : s ≤ d := by omega
  have halpha : ∀ δ : BinaryWord s, pairDiam (blockC d s (alphaWord s)) (blockC d s δ) ≤ d - s :=
    fun δ ↦ calc
      pairDiam (blockC d s (alphaWord s)) (blockC d s δ)
        ≤ binPairDiam (blockB d s (alphaWord s)) (blockB d s δ) + binInner (alphaWord s) δ :=
          pairDiam_blockC_le hsd _ _
      _ ≤ (d - s) + 0 := by
          rw [binInner_alphaWord_left]
          exact Nat.add_le_add_right (binPairDiam_le _ _) 0
      _ = d - s := by simp
  have homega : ∀ {δ : BinaryWord s}, δ ≠ alphaWord s →
      pairDiam (blockC d s (omegaWord s)) (blockC d s δ) ≤ d - s := fun {δ} hδα ↦ calc
    pairDiam (blockC d s (omegaWord s)) (blockC d s δ)
      ≤ binPairDiam (blockB d s (omegaWord s)) (blockB d s δ) + binInner (omegaWord s) δ :=
        pairDiam_blockC_le hsd _ _
    _ ≤ (d - s - binWeight δ) + binWeight δ := by
        rw [binInner_omegaWord_left]
        exact Nat.add_le_add_right (binPairDiam_omega_le hd hs hds hδα) _
    _ = d - s := Nat.sub_add_cancel ((binWeight_le δ).trans (by omega))
  by_cases hεα : ε = alphaWord s
  · subst hεα; exact halpha γ
  · by_cases hγα : γ = alphaWord s
    · subst hγα; rw [pairDiam_comm]; exact halpha ε
    · by_cases hεω : ε = omegaWord s
      · subst hεω; exact homega hγα
      · by_cases hγω : γ = omegaWord s
        · subst hγω; rw [pairDiam_comm]; exact homega hεα
        · have hdiam := (binPairDiam_blockB_le hd hs hds hεα hεω hγα hγω).trans (min_le_left _ _)
          have hi : binInner ε γ ≤ d - s :=
            (binInner_le_binWeight_left ε γ).trans ((binWeight_le ε).trans (by omega))
          calc pairDiam (blockC d s ε) (blockC d s γ)
              ≤ binPairDiam (blockB d s ε) (blockB d s γ) + binInner ε γ :=
                pairDiam_blockC_le hsd _ _
            _ ≤ (d - s - binInner ε γ) + binInner ε γ := Nat.add_le_add_right hdiam _
            _ = d - s := Nat.sub_add_cancel hi

/-- **Lemma 5** (Section 2): for $d$ even, $s \ge 1$, and $2s \le d$, the union code
$\mathcal{C} = \bigcup_{\varepsilon \in I^s} C_\varepsilon \subseteq S^d$ is
$(d - s)$-neighborly. -/
theorem isKNeighborlyCode_jokerCode {d s : ℕ} (hd : Even d) (hs : 1 ≤ s) (hds : 2 * s ≤ d) :
    IsKNeighborlyCode (d - s) (jokerCode d s) := by
  rw [isKNeighborlyCode_iff]
  intro u hu v hv huv
  rw [mem_jokerCode] at hu hv
  obtain ⟨ε, hε⟩ := hu
  obtain ⟨γ, hγ⟩ := hv
  refine ⟨?_, (ternaryDist_le_pairDiam hε hγ).trans (pairDiam_blockC_le_sub hd hs hds ε γ)⟩
  rw [mem_blockC] at hε hγ
  rcases hε with ⟨x, hx, w₁, hw₁, rfl⟩
  rcases hγ with ⟨y, hy, w₂, hw₂, rfl⟩
  rw [ternaryDist_appendCodeWord (by omega)]
  rcases eq_or_ne ε γ with rfl | hne
  · by_cases hxy : x = y
    · subst hxy
      exact Nat.le_add_left _ _ |>.trans'
        (one_le_ternaryDist_of_mem_starPower hw₁ hw₂ fun h ↦ huv (by rw [h]))
    · exact Nat.le_add_right _ _ |>.trans' (hammingDist_pos.mpr hxy)
  · have hxy : x ≠ y := fun heq ↦ Finset.disjoint_left.mp
      (blockB_pairwiseDisjoint hs hds (mem_univ ε) (mem_univ γ) hne) hx (heq ▸ hy)
    exact Nat.le_add_right _ _ |>.trans' (hammingDist_pos.mpr hxy)

/-- Cardinality of the $(d - s)$-neighborly code $\mathcal{C} \subseteq S^d$:
$|\mathcal{C}| = \sum_{i=0}^{d/2-s} \binom{d-s}{i} + \sum_{k=1}^{s-1} 2^k \binom{d-s}{d/2-s+k} +
2^s \sum_{i=d/2}^{d-s} \binom{d-s}{i}$. -/
theorem card_jokerCode {d s : ℕ} (hs : 1 ≤ s) (hds : 2 * s ≤ d) :
    #(jokerCode d s) =
      (∑ i ∈ Finset.Icc 0 (d / 2 - s), (d - s).choose i) +
        (∑ k ∈ Finset.Icc 1 (s - 1), 2 ^ k * (d - s).choose (d / 2 - s + k)) +
          2 ^ s * ∑ i ∈ Finset.Icc (d / 2) (d - s), (d - s).choose i := by
  have hsd : s ≤ d := by omega
  rw [jokerCode_def, card_biUnion (fun ε _ γ _ hne ↦
    blockC_pairwiseDisjoint hs hds (mem_univ ε) (mem_univ γ) hne)]
  have hcardC : ∑ ε : BinaryWord s, #(blockC d s ε) =
      ∑ ε : BinaryWord s, #(blockB d s ε) * 2 ^ binWeight ε :=
    sum_congr rfl fun ε _ ↦ card_blockC hsd ε
  have hfib :
      ∑ ε : BinaryWord s, #(blockB d s ε) * 2 ^ binWeight ε =
        ∑ k ∈ Finset.Icc 0 s,
          ∑ ε ∈ univ.filter (fun ε : BinaryWord s ↦ binWeight ε = k),
            #(blockB d s ε) * 2 ^ k := by
    rw [← sum_fiberwise_of_maps_to (g := binWeight)
      (fun ε _ ↦ mem_Icc.mpr ⟨Nat.zero_le _, binWeight_le ε⟩)]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun ε hε ↦ ?_
    rw [(mem_filter.mp hε).2]
  have hIcc_split : ∀ F : ℕ → ℕ,
      ∑ k ∈ Finset.Icc 0 s, F k = F 0 + (∑ k ∈ Finset.Icc 1 (s - 1), F k) + F s := by
    intro F
    have h0_split : Finset.Icc 0 s = insert 0 (Finset.Icc 1 s) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hs_split : Finset.Icc 1 s = insert s (Finset.Icc 1 (s - 1)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [h0_split, sum_insert (by simp), hs_split,
      sum_insert (by simp only [mem_Icc]; omega)]
    omega
  have hzero_fil : (univ.filter fun ε : BinaryWord s ↦ binWeight ε = 0) = {alphaWord s} := by
    ext ε
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨eq_alphaWord_of_binWeight_eq_zero, fun h ↦ by simp [h]⟩
  have hself_fil : (univ.filter fun ε : BinaryWord s ↦ binWeight ε = s) = {omegaWord s} := by
    ext ε
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨eq_omegaWord_of_binWeight_eq_self, fun h ↦ by simp [h]⟩
  rw [hcardC, hfib, hIcc_split]
  have term0 :
      ∑ ε ∈ univ.filter (fun ε : BinaryWord s ↦ binWeight ε = 0),
          #(blockB d s ε) * 2 ^ 0 =
        ∑ i ∈ Finset.Icc 0 (d / 2 - s), (d - s).choose i := by
    rw [hzero_fil, sum_singleton, blockB_alpha, pow_zero, mul_one, card_sliceX_zero]
  have term_mid :
      ∑ k ∈ Finset.Icc 1 (s - 1),
          ∑ ε ∈ univ.filter (fun ε : BinaryWord s ↦ binWeight ε = k),
            #(blockB d s ε) * 2 ^ k =
        ∑ k ∈ Finset.Icc 1 (s - 1), 2 ^ k * (d - s).choose (d / 2 - s + k) := by
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_Icc] at hk
    rw [← sum_mul, mul_comm, (blockB_definesPartition d hk.1 hk.2).sum_card_eq,
      card_sliceX_mid hk.1 (by omega)]
  have term_self :
      ∑ ε ∈ univ.filter (fun ε : BinaryWord s ↦ binWeight ε = s),
          #(blockB d s ε) * 2 ^ s =
        2 ^ s * ∑ i ∈ Finset.Icc (d / 2) (d - s), (d - s).choose i := by
    rw [hself_fil, sum_singleton, blockB_omega d hs, mul_comm, card_sliceX_self d hs]
  rw [term0, term_mid, term_self]

/-- **Theorem 1**: for positive integers $s, d$ with $d$ even and $2s \le d$,
$n(d - s, d) \ge \sum_{i=0}^{d/2-s} \binom{d-s}{i} + \sum_{k=1}^{s-1} 2^k \binom{d-s}{d/2-s+k} +
2^s \sum_{i=d/2}^{d-s} \binom{d-s}{i}$. -/
theorem neighborlyBoxNumber_sub_ge {d s : ℕ} (hd : Even d) (hs : 1 ≤ s) (hds : 2 * s ≤ d) :
    (∑ i ∈ Finset.Icc 0 (d / 2 - s), (d - s).choose i) +
      (∑ k ∈ Finset.Icc 1 (s - 1), 2 ^ k * (d - s).choose (d / 2 - s + k)) +
        2 ^ s * ∑ i ∈ Finset.Icc (d / 2) (d - s), (d - s).choose i ≤
      neighborlyBoxNumber (d - s) d := by
  rw [← card_jokerCode hs hds, neighborlyBoxNumber_eq_neighborlyCodeNumber]
  exact (isKNeighborlyCode_jokerCode hd hs hds).card_le_neighborlyCodeNumber

end Papers.arxiv_2508_20648

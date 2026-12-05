module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Liber, "On the Independence
   Numbers of the Cyclic Van der Waerden Hypergraphs", arXiv:2509.07926v2,
   https://arxiv.org/abs/2509.07926. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07926.Implications

/-!
# Chromatic Bounds for $k < m$, Cyclic Van der Waerden Lower Bounds, and Future Directions

Formalizes Lemma 4.4 (`\label{lemforklessm}`, with a counterexample to the unrestricted statement
for wrapping progressions and repaired theorems for non-cycling progressions and subsets of $F^k$),
Proposition 4.5 (`\label{prop:4.3new}`: $2 \le \chi(mk, k) \le 3 + \lceil \frac{(m-k)k}{k-1} \rceil$
for $3 \le k < m$), Section 4.2 (Lower Bounds for Cyclic Van der Waerden Numbers $W_c(k, r)$:
Propositions 4.6, 4.7 `\label{prop:finalneed}`, and 4.8), and Section 5 (`\label{sec:future}`:
Areas for Future Research, including the cyclic-interval transversal lower bound and Conjecture 5.1
`\label{conj:5.1}`) of Benjamin Liber, *On the Independence Numbers of the Cyclic Van der Waerden
Hypergraphs* (`arXiv:2509.07926v2`).

## Main declarations

- `Papers.arxiv_2509_07926.counterexample_lemma4_4_zmod16`,
  `Papers.arxiv_2509_07926.counterexample_lemma4_4`:
  genuine-carrier counterexample ($k = 4, m = 5, S = \{1, 7, 8, 14\} \subseteq \{0, \ldots, 15\}$)
  showing that an arbitrary subset $S \subseteq \{0, \ldots, k^2 - 1\}$ that is AP-free mod $k^2$
  can still form a wrapping $k$-term cyclic arithmetic progression mod $mk$.
- `Papers.arxiv_2509_07926.not_isCyclicArithProgWithDiff_not_progCycles_of_isAPFree_sq`:
  repaired Lemma 4.4 for non-cycling progressions, complemented by
  `isAPFree_altPartFirst_constructedFTrunc` and `isAPFree_altPartSecond_constructedFTrunc` for the
  alternating subsets $F^{k'}, F^{k''} \subseteq F^k$ used in Proposition 4.5.
- `Papers.arxiv_2509_07926.constructedFRem`,
  `Papers.arxiv_2509_07926.mem_constructedFRem_iff`,
  `Papers.arxiv_2509_07926.card_constructedFRem`:
  the remainder set $E = F \setminus F^k$ and its exact cardinality $|E| = (m - k)k$.
- `Papers.arxiv_2509_07926.cyclicChromaticNum_mul_bounds_of_lt`:
  Proposition 4.5,
  $2 \le \chi(mk, k) \le 3 + \lceil \frac{(m - k)k}{k - 1} \rceil$ for $3 \le k < m$.
- `Papers.arxiv_2509_07926.mul_sub_one_lt_cyclicVanDerWaerden_two`,
  `Papers.arxiv_2509_07926.sq_lt_cyclicVanDerWaerden_three`,
  `Papers.arxiv_2509_07926.mul_lt_cyclicVanDerWaerden_of_lt`:
  Propositions 4.6, 4.7, and 4.8 bounding $W_c(k, r)$ from below.
- `Papers.arxiv_2509_07926.ceil_div_le_card_of_inter_cyclicIntervalSet_nonempty`,
  `Papers.arxiv_2509_07926.ceil_div_le_card_tailIntervalSet`,
  `Papers.arxiv_2509_07926.Conjecture5_1Statement`,
  `Papers.arxiv_2509_07926.conjecture5_1_of_n_eq_one`,
  `Papers.arxiv_2509_07926.mem_commonDiffGcdSet_mul_mul_imp`,
  `Papers.arxiv_2509_07926.not_conjecture5_1_three_two_two`:
  Section 5 transversal lower bound and analysis of Conjecture 5.1.

## Source correspondence

- `\label{lemforklessm}` (lines 520–526): `counterexample_lemma4_4`,
  `not_isCyclicArithProgWithDiff_not_progCycles_of_isAPFree_sq`.
- `\label{prop:4.3new}` (lines 528–538): `constructedFRem`, `card_constructedFRem`,
  `cyclicChromaticNum_mul_bounds_of_lt`.
- Section 4.2 Propositions 4.6–4.8 (lines 546–568):
  `mul_sub_one_lt_cyclicVanDerWaerden_two`, `sq_lt_cyclicVanDerWaerden_three`,
  `mul_lt_cyclicVanDerWaerden_of_lt`.
- Section 5 (`\label{sec:future}`, lines 570–580):
  `ceil_div_le_card_of_inter_cyclicIntervalSet_nonempty`, `ceil_div_le_card_tailIntervalSet`,
  `Conjecture5_1Statement`, `conjecture5_1_of_n_eq_one`, `mem_commonDiffGcdSet_mul_mul_imp`,
  `not_conjecture5_1_three_two_two`.

## Formalization Notes

- **Lemma 4.4 (`\label{lemforklessm}`, lines 520–526)**: The unrestricted claim that *any* subset
  $S \subseteq \{0, 1, \ldots, k^2 - 1\}$ with no $k$-term cyclic arithmetic progression mod $k^2$
  also has no $k$-term cyclic arithmetic progression mod $mk$ for $m \ge k$ fails when a progression
  mod $mk$ wraps around $mk$: for $k = 4, m = 5$, $S = \{1, 7, 8, 14\} \subseteq \{0, \ldots, 15\}$
  has no $4$-term cyclic arithmetic progression mod $16$ (`counterexample_lemma4_4`), yet
  $\{7, 14, 1, 8\} \equiv (7, 14, 21, 28) \pmod{20}$ is a $4$-term cyclic arithmetic progression mod
  $20$. The claim holds for all non-cycling progressions
  (`not_isCyclicArithProgWithDiff_not_progCycles_of_isAPFree_sq`) and holds unconditionally for the
  alternating subsets $F^{k'}$ and $F^{k''}$ of $F^k$ to which Lemma 4.4 is applied in Proposition
  4.5 (`isAPFree_altPartFirst_constructedFTrunc`, `isAPFree_altPartSecond_constructedFTrunc`), so
  Proposition 4.5 and Proposition 4.8 hold exactly as stated.
-/

public section

open scoped Finset

namespace Papers.arxiv_2509_07926

/-! ### 1. Lemma 4.4: Counterexample and Repaired Forms -/

/-- The subset $S = \{1, 7, 8, 14\} \subseteq \mathbb{Z}_{16}$ ($k = 4, k^2 = 16$) used in
`counterexample_lemma4_4`. -/
def counterexample_lemma4_4_zmod16 : Finset (ZMod (4 * 4)) :=
  {1, 7, 8, 14}

theorem counterexample_lemma4_4_zmod16_def :
    counterexample_lemma4_4_zmod16 = ({1, 7, 8, 14} : Finset (ZMod (4 * 4))) := by rfl

/-- **Counterexample to unrestricted Lemma 4.4**: for $k = 4 \ge 3$ and
$m = 5 \ge k$, the subset $S = \{1, 7, 8, 14\} \subseteq \{0, 1, \ldots, 4^2 - 1\}$ contains no
$4$-term cyclic arithmetic progression mod $4^2 = 16$, yet its value-preserving image in
$\mathbb{Z}_{5 \cdot 4} = \mathbb{Z}_{20}$ is a $4$-term cyclic arithmetic progression mod $20$
(with base $7$ and common difference $7$: $(7, 14, 21, 28) \equiv (7, 14, 1, 8) \pmod{20}$). -/
theorem counterexample_lemma4_4 :
    (∀ x ∈ counterexample_lemma4_4_zmod16, x.val ≤ 4 * 4 - 1) ∧
    IsAPFree (4 * 4) 4 counterexample_lemma4_4_zmod16 ∧
    IsCyclicArithProgWithDiff (5 * 4) 4
      (counterexample_lemma4_4_zmod16.image (liftZModSq 5 4)) 7 ∧
    ¬ IsAPFree (5 * 4) 4 (counterexample_lemma4_4_zmod16.image (liftZModSq 5 4)) := by
  have h1 : ∀ x ∈ counterexample_lemma4_4_zmod16, x.val ≤ 4 * 4 - 1 := by
    simp only [counterexample_lemma4_4_zmod16_def]
    decide
  have h2 : IsAPFree (4 * 4) 4 counterexample_lemma4_4_zmod16 := by
    rw [isAPFree_iff]
    intro A hA hsub
    rcases isCyclicArithProg_iff.mp hA with ⟨d, hdA⟩
    rcases isCyclicArithProgWithDiff_iff.mp hdA with ⟨hd0, hd16, hcardA, t, rfl⟩
    have hcardS : #counterexample_lemma4_4_zmod16 = 4 := by
      simp only [counterexample_lemma4_4_zmod16_def]
      decide
    have hEq : cyclicArithProgSet (4 * 4) 4 t d = counterexample_lemma4_4_zmod16 :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem_d : d ∈ Finset.Ioo 0 16 := Finset.mem_Ioo.mpr ⟨hd0, hd16⟩
    have hnot : ¬ ∃ d' ∈ Finset.Ioo 0 16, ∃ t' : ZMod 16,
        cyclicArithProgSet 16 4 t' d' = counterexample_lemma4_4_zmod16 := by
      simp only [counterexample_lemma4_4_zmod16_def, cyclicArithProgSet_def]
      decide
    exact hnot ⟨d, hmem_d, t, hEq⟩
  have h3 : IsCyclicArithProgWithDiff (5 * 4) 4
      (counterexample_lemma4_4_zmod16.image (liftZModSq 5 4)) 7 := by
    have hlift : liftZModSq 5 4 = fun x : ZMod (4 * 4) ↦ (x.val : ZMod (5 * 4)) :=
      funext (liftZModSq_def 5 4)
    rw [isCyclicArithProgWithDiff_iff]
    refine ⟨by decide, by decide, ?_, (7 : ZMod 20), ?_⟩
    · simp only [counterexample_lemma4_4_zmod16_def, hlift]
      decide
    · simp only [counterexample_lemma4_4_zmod16_def, cyclicArithProgSet_def, hlift]
      decide
  refine ⟨h1, h2, h3, ?_⟩
  rw [isAPFree_iff]
  intro hfree
  exact hfree _ (isCyclicArithProg_iff.mpr ⟨7, h3⟩) Finset.Subset.rfl

/-- **Repaired Lemma 4.4 for non-cycling progressions**: let
$3 \le k \le m$ and let $S \subseteq \mathbb{Z}_{k^2}$ be AP-free mod $k^2$. Then the lifted subset
$S.\mathrm{image}(\mathrm{liftZModSq}\ m\ k) \subseteq
\{x \in \mathbb{Z}_{mk} : x.\mathrm{val} \le k^2 - 1\}$
contains no non-cycling $k$-term cyclic arithmetic progression mod $mk$. -/
theorem not_isCyclicArithProgWithDiff_not_progCycles_of_isAPFree_sq {m k d : ℕ}
    {S : Finset (ZMod (k * k))} {t : ZMod (m * k)} (hk : 3 ≤ k) (hkm : k ≤ m)
    (hS : IsAPFree (k * k) k S)
    (hA : IsCyclicArithProgWithDiff (m * k) k (cyclicArithProgSet (m * k) k t d) d)
    (hnc : ¬ ProgCycles (m * k) k t d) :
    ¬ cyclicArithProgSet (m * k) k t d ⊆ S.image (liftZModSq m k) := by
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  have : NeZero (k * k) := ⟨(Nat.mul_pos hk0 hk0).ne'⟩
  have : NeZero (m * k) := ⟨(Nat.mul_pos hm0 hk0).ne'⟩
  intro hsub
  have hd0 : 0 < d := (isCyclicArithProgWithDiff_iff.mp hA).1
  have hd_mk : d < m * k := (isCyclicArithProgWithDiff_iff.mp hA).2.1
  let x : ℕ → ZMod (m * k) := fun i ↦ t + i • (d : ZMod (m * k))
  have hx_lt_kk : ∀ i < k, (x i).val < k * k := by
    intro i hi
    have hmem : x i ∈ S.image (liftZModSq m k) :=
      hsub (mem_cyclicArithProgSet_iff.mpr ⟨⟨i, hi⟩, rfl⟩)
    rcases Finset.mem_image.mp hmem with ⟨z, _, hz⟩
    rw [← hz, val_liftZModSq hk0 hkm]
    exact z.val_lt
  have hx_mono : ∀ i : ℕ, i + 1 < k → (x i).val < (x (i + 1)).val := by
    intro i hi
    rw [progCycles_def] at hnc
    push Not at hnc
    exact hnc ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp [Fin.lt_def])
  have hx_step : ∀ i : ℕ, i + 1 < k → (x (i + 1)).val = (x i).val + d := by
    intro i hi
    have hlt := hx_mono i hi
    have hsucc : x (i + 1) = x i + (d : ZMod (m * k)) := by
      dsimp [x]; rw [succ_nsmul, add_assoc]
    have hcast : x (i + 1) = (((x i).val + d : ℕ) : ZMod (m * k)) := by
      rw [hsucc]
      conv_lhs => rw [← ZMod.natCast_zmod_val (x i)]
      push_cast
      rfl
    by_cases hsum_lt : (x i).val + d < m * k
    · rw [hcast, ZMod.val_natCast_of_lt hsum_lt]
    · exfalso
      have hge : m * k ≤ (x i).val + d := by omega
      have hsub_lt : (x i).val + d - m * k < m * k := by
        have := (x i).val_lt
        omega
      have hval : (x (i + 1)).val = (x i).val + d - m * k := by
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt]
      omega
  have hx_linear : ∀ i < k, (x i).val = t.val + i * d := by
    intro i
    induction i with
    | zero => intro _; simp [x]
    | succ i ih =>
      intro hi
      rw [hx_step i hi, ih (by omega)]
      ring
  have hlast_lt : t.val + (k - 1) * d < k * k := by
    have h1 := hx_lt_kk (k - 1) (by omega)
    rwa [hx_linear (k - 1) (by omega)] at h1
  have hd_lt_kk : d < k * k := by
    have : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  let t₀ : ZMod (k * k) := (t.val : ZMod (k * k))
  have ht₀_val : t₀.val = t.val := ZMod.val_natCast_of_lt (by omega)
  let A₀ : Finset (ZMod (k * k)) := cyclicArithProgSet (k * k) k t₀ d
  have hA₀_val : ∀ i : Fin k, (t₀ + (i.1 : ℕ) • (d : ZMod (k * k))).val = t.val + i.1 * d := by
    intro i
    have hcast :
        t₀ + (i.1 : ℕ) • (d : ZMod (k * k)) = ((t.val + i.1 * d : ℕ) : ZMod (k * k)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val t₀, ht₀_val, nsmul_eq_mul]
      push_cast
      rfl
    have hlt_i : t.val + i.1 * d < k * k := by
      have : i.1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    rw [hcast, ZMod.val_natCast_of_lt hlt_i]
  have hA₀_prog : IsCyclicArithProg (k * k) k A₀ := by
    rw [isCyclicArithProg_iff]
    refine ⟨d, ?_⟩
    rw [isCyclicArithProgWithDiff_iff_isNondegArithProg]
    refine ⟨hd0, hd_lt_kk, t₀, ?_, rfl⟩
    rw [ZMod.isNondegArithProg_iff]
    intro i₁ i₂ hEq
    have hval := congrArg ZMod.val hEq
    rw [hA₀_val i₁, hA₀_val i₂] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd0 (Nat.add_left_cancel hval))
  have hA₀_sub : A₀ ⊆ S := by
    intro z hz
    rcases mem_cyclicArithProgSet_iff.mp hz with ⟨i, rfl⟩
    have hmem_img : x i.1 ∈ S.image (liftZModSq m k) :=
      hsub (mem_cyclicArithProgSet_iff.mpr ⟨i, rfl⟩)
    rcases Finset.mem_image.mp hmem_img with ⟨w, hwS, hw_eq⟩
    have hzw : t₀ + (i.1 : ℕ) • (d : ZMod (k * k)) = w := by
      apply ZMod.val_injective
      rw [hA₀_val i, ← hx_linear i.1 i.2, ← hw_eq, val_liftZModSq hk0 hkm]
    rwa [hzw]
  exact (isAPFree_iff.mp hS) A₀ hA₀_prog hA₀_sub

/-! ### 2. Remainder Set $E = F \setminus F^k$ and Proposition 4.5 -/

/-- The remainder set
$E := F \setminus F^k = \{x \in \mathrm{constructedF}(m, k) : k^2 \le x.\mathrm{val}\}$
defined in the proof of Proposition 4.5 (line 537). -/
noncomputable def constructedFRem (m k : ℕ) : Finset (ZMod (m * k)) :=
  constructedF m k \ constructedFTrunc m k

theorem constructedFRem_def (m k : ℕ) :
    constructedFRem m k = constructedF m k \ constructedFTrunc m k := by rfl

/-- When $3 \le k \le m$, an element $x \in \mathbb{Z}_{mk}$ belongs to
`constructedFRem m k` if and only if $k^2 \le x.\mathrm{val}$. -/
theorem mem_constructedFRem_iff {m k : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m) (x : ZMod (m * k)) :
    x ∈ constructedFRem m k ↔ k * k ≤ x.val := by
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  rw [constructedFRem_def, Finset.mem_sdiff, mem_constructedFTrunc_iff]
  refine ⟨fun ⟨hxF, hnot⟩ ↦ not_lt.mp fun hlt ↦ hnot ⟨hxF, hlt⟩,
    fun hge ↦ ⟨?_, fun ⟨_, hlt⟩ ↦ by omega⟩⟩
  rw [mem_constructedF_iff_val_mod hm0 hk]
  have hdiv_ge : k ≤ x.val / k := (Nat.le_div_iff_mul_le hk0).mpr hge
  have hk_mem : k ∈ commonDiffGcdSet (m * k) k :=
    (mem_commonDiffGcdSet_mul_iff hm0 hk).mpr ⟨by omega, hkm, dvd_rfl⟩
  have hbk : blockMaxDivisor m k (x.val / k + 1) = k := by
    have hle : blockMaxDivisor m k (x.val / k + 1) ≤ k :=
      Nat.le_of_dvd hk0
        (blockMaxDivisor_mem_and_le hm0 hk (Nat.le_add_left 1 (x.val / k))).2.2.2.2
    have hge_k := le_blockMaxDivisor hk_mem (by omega : k ≤ x.val / k + 1)
    omega
  rw [hbk, Nat.sub_self]
  exact Nat.zero_le _

/-- **Cardinality of $E = F \setminus F^k$ (proof of Proposition 4.5, line 537)**: for
$3 \le k \le m$, $|E| = (m - k) \cdot k$. -/
theorem card_constructedFRem {m k : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m) :
    #(constructedFRem m k) = (m - k) * k := by
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  have : NeZero (m * k) := ⟨(Nat.mul_pos hm0 hk0).ne'⟩
  have hEq :
      constructedFRem m k =
        (Finset.Ico (k * k) (m * k)).image (fun n : ℕ ↦ (n : ZMod (m * k))) := by
    ext x
    rw [mem_constructedFRem_iff hk hkm, Finset.mem_image]
    refine ⟨fun hge ↦ ⟨x.val, Finset.mem_Ico.mpr ⟨hge, x.val_lt⟩, ZMod.natCast_zmod_val x⟩, ?_⟩
    rintro ⟨n, hn, rfl⟩
    rcases Finset.mem_Ico.mp hn with ⟨hlo, hhi⟩
    rwa [ZMod.val_natCast_of_lt hhi]
  have hinj : Set.InjOn (fun n : ℕ ↦ (n : ZMod (m * k))) (Finset.Ico (k * k) (m * k) : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ hEq_cast
    rw [Finset.mem_coe, Finset.mem_Ico] at hn₁ hn₂
    have hval := congrArg ZMod.val hEq_cast
    rwa [ZMod.val_natCast_of_lt hn₁.2, ZMod.val_natCast_of_lt hn₂.2] at hval
  rw [hEq, Finset.card_image_of_injOn hinj, Nat.card_Ico, Nat.sub_mul]

/-- The $j$-th slice $E_j$ of $E = \mathrm{constructedFRem}(m, k)$ of size at most $k - 1$ used in
the proof of Proposition 4.5 (line 537). -/
noncomputable def constructedFRemSlice (m k j : ℕ) : Finset (ZMod (m * k)) :=
  (constructedFRem m k).filter (fun x ↦ (x.val - k * k) / (k - 1) = j)

theorem constructedFRemSlice_def (m k j : ℕ) :
    constructedFRemSlice m k j =
      (constructedFRem m k).filter (fun x ↦ (x.val - k * k) / (k - 1) = j) := by rfl

/-- Each slice `constructedFRemSlice m k j` ($3 \le k \le m$) has cardinality at most $k - 1$ and is
therefore AP-free mod $mk$. -/
theorem card_constructedFRemSlice_le_and_isAPFree {m k j : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m) :
    #(constructedFRemSlice m k j) ≤ k - 1 ∧
    IsAPFree (m * k) k (constructedFRemSlice m k j) := by
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  have : NeZero (m * k) := ⟨(Nat.mul_pos hm0 hk0).ne'⟩
  have hcard_le : #(constructedFRemSlice m k j) ≤ k - 1 := by
    let f : ZMod (m * k) → ℕ := fun x ↦ (x.val - k * k) % (k - 1)
    have hinj : Set.InjOn f (constructedFRemSlice m k j : Set (ZMod (m * k))) := by
      intro x hx y hy hfeq
      rw [Finset.mem_coe, constructedFRemSlice_def, Finset.mem_filter] at hx hy
      have hx_ge := (mem_constructedFRem_iff hk hkm x).mp hx.1
      have hy_ge := (mem_constructedFRem_iff hk hkm y).mp hy.1
      have hdx : (k - 1) * ((x.val - k * k) / (k - 1)) + (x.val - k * k) % (k - 1) =
          x.val - k * k := Nat.div_add_mod (x.val - k * k) (k - 1)
      have hdy : (k - 1) * ((y.val - k * k) / (k - 1)) + (y.val - k * k) % (k - 1) =
          y.val - k * k := Nat.div_add_mod (y.val - k * k) (k - 1)
      rw [hx.2] at hdx
      rw [hy.2] at hdy
      dsimp [f] at hfeq
      apply ZMod.val_injective
      omega
    have hsub : (constructedFRemSlice m k j).image f ⊆ Finset.range (k - 1) := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨x, _, rfl⟩
      rw [Finset.mem_range]
      exact Nat.mod_lt _ (by omega)
    calc #(constructedFRemSlice m k j)
        = #((constructedFRemSlice m k j).image f) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(Finset.range (k - 1)) := Finset.card_le_card hsub
      _ = k - 1 := Finset.card_range (k - 1)
  refine ⟨hcard_le, ?_⟩
  rw [isAPFree_iff]
  intro A hA hsub
  have hcardA : #A = k := hA.card_eq
  have hle : #A ≤ #(constructedFRemSlice m k j) := Finset.card_le_card hsub
  omega

/-- **Chromatic bounds for $3 \le k < m$ (`\label{prop:4.3new}`, Proposition 4.5)**: let
$3 \le k < m$. Then
$$2 \le \chi(mk, k) \le 3 + \left\lceil \frac{(m - k) \cdot k}{k - 1} \right\rceil.$$ -/
theorem cyclicChromaticNum_mul_bounds_of_lt {m k : ℕ} [NeZero (m * k)] (hk : 3 ≤ k)
    (hkm : k < m) :
    2 ≤ cyclicChromaticNum (m * k) k ∧
    cyclicChromaticNum (m * k) k ≤ 3 + ((m - k) * k + (k - 2)) / (k - 1) := by
  have hm0 : 0 < m := by omega
  have hkm_le : k ≤ m := hkm.le
  refine ⟨two_le_cyclicChromaticNum hk (Nat.le_mul_of_pos_left k hm0), ?_⟩
  set γ := ((m - k) * k + (k - 2)) / (k - 1)
  have h3_le : 3 ≤ 3 + γ := Nat.le_add_right 3 γ
  let P : Fin (3 + γ) → Finset (ZMod (m * k)) := fun i ↦
    if i.1 = 0 then constructedB m k
    else if i.1 = 1 then altPartFirst (constructedFTrunc m k) k
    else if i.1 = 2 then altPartSecond (constructedFTrunc m k) k
    else constructedFRemSlice m k (i.1 - 3)
  apply cyclicChromaticNum_le_of_isAPFree_cover hk (Nat.pos_of_ne_zero (by omega)) P
  · intro x
    by_cases hxF : x ∈ constructedF m k
    · by_cases hxlt : x.val < k * k
      · have hxTrunc : x ∈ constructedFTrunc m k := mem_constructedFTrunc_iff.mpr ⟨hxF, hxlt⟩
        have hunion := (altPartFirst_union_altPartSecond (constructedFTrunc m k) k).1
        rw [← hunion, Finset.mem_union] at hxTrunc
        rcases hxTrunc with hx1 | hx2
        · exact ⟨⟨1, by omega⟩, by simp [P, hx1]⟩
        · exact ⟨⟨2, by omega⟩, by simp [P, hx2]⟩
      · have hxRem : x ∈ constructedFRem m k :=
          (mem_constructedFRem_iff hk hkm_le x).mpr (by omega)
        set j := (x.val - k * k) / (k - 1)
        have hj_lt : j < γ := by
          dsimp [j, γ]
          have hx_lt_mk : x.val < m * k := x.val_lt
          have hsub_lt : x.val - k * k < (m - k) * k := by
            rw [Nat.sub_mul]
            omega
          have hle_num : x.val - k * k ≤ (m - k) * k - 1 := by omega
          have hdiv_mod :
              (k - 1) * (((m - k) * k - 1) / (k - 1)) + ((m - k) * k - 1) % (k - 1) =
                (m - k) * k - 1 := Nat.div_add_mod ((m - k) * k - 1) (k - 1)
          have hmod_lt : ((m - k) * k - 1) % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
          have hpos_prod : 1 ≤ (m - k) * k := Nat.mul_pos (by omega) (by omega)
          have hj_le : (x.val - k * k) / (k - 1) ≤ ((m - k) * k - 1) / (k - 1) :=
            Nat.div_le_div_right hle_num
          have hγ_ge : ((m - k) * k - 1) / (k - 1) + 1 ≤ ((m - k) * k + (k - 2)) / (k - 1) := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            have : (((m - k) * k - 1) / (k - 1) + 1) * (k - 1) =
                (k - 1) * (((m - k) * k - 1) / (k - 1)) + (k - 1) := by ring
            omega
          omega
        refine ⟨⟨3 + j, Nat.add_lt_add_left hj_lt 3⟩, ?_⟩
        have hmem_slice : x ∈ constructedFRemSlice m k j := by
          rw [constructedFRemSlice_def, Finset.mem_filter]
          exact ⟨hxRem, rfl⟩
        have h3_le_j : 3 ≤ 3 + j := Nat.le_add_right 3 j
        have h1 : 3 + j ≠ 1 := by omega
        have h2 : 3 + j ≠ 2 := by omega
        have hsub3 : 3 + j - 3 = j := Nat.add_sub_cancel_left 3 j
        dsimp [P]
        simp [h1, h2, hsub3, hmem_slice]
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp [P, constructedB_def, hxF]
  · intro i
    dsimp [P]
    split_ifs with h0 h1 h2
    · exact isAPFree_constructedB hm0 hk
    · exact isAPFree_altPartFirst_constructedFTrunc hk hkm_le
    · exact isAPFree_altPartSecond_constructedFTrunc hk hkm_le
    · exact (card_constructedFRemSlice_le_and_isAPFree hk hkm_le).2

/-! ### 3. Section 4.2: Lower Bounds for Cyclic Van der Waerden Numbers $W_c(k, r)$ -/

/-- For any $k \ge 3$ and $1 \le m \le k - 1$, $W_c(k, 2) > mk$ (first step of the proof of
Proposition 4.6, line 551). -/
theorem mul_lt_cyclicVanDerWaerden_two_of_le_sub_one {m k : ℕ} (hm1 : 1 ≤ m) (hk : 3 ≤ k)
    (hmk : m ≤ k - 1) :
    m * k < Nat.cyclicVanDerWaerden 2 k := by
  have : NeZero (m * k) := ⟨(Nat.mul_pos (by omega) (by omega)).ne'⟩
  have hχ := cyclicChromaticNum_mul_eq_two_of_lt (by omega : 0 < m) hk (by omega : m < k)
  exact lt_cyclicVanDerWaerden_of_cyclicChromaticNum_eq hk (by decide) hχ

/-- **Lower bound for $W_c(k, 2)$ (Proposition 4.6, lines 546–552)**: for $k \ge 3$,
$W_c(k, 2) > k(k - 1)$. -/
theorem mul_sub_one_lt_cyclicVanDerWaerden_two {k : ℕ} (hk : 3 ≤ k) :
    k * (k - 1) < Nat.cyclicVanDerWaerden 2 k := by
  rw [mul_comm]
  exact mul_lt_cyclicVanDerWaerden_two_of_le_sub_one (by omega) hk le_rfl

/-- **Lower bound for $W_c(k, 3)$ (`\label{prop:finalneed}`, Proposition 4.7, lines 554–560)**: for
$k \ge 3$, $W_c(k, 3) > k^2$. -/
theorem sq_lt_cyclicVanDerWaerden_three {k : ℕ} (hk : 3 ≤ k) :
    k ^ 2 < Nat.cyclicVanDerWaerden 3 k ∧ k * k < Nat.cyclicVanDerWaerden 3 k := by
  have : NeZero (k * k) := ⟨(Nat.mul_pos (by omega) (by omega)).ne'⟩
  have hlt : k * k < Nat.cyclicVanDerWaerden 3 k :=
    lt_cyclicVanDerWaerden_of_cyclicChromaticNum_le hk (by decide)
      (cyclicChromaticNum_sq_bounds hk).2
  exact ⟨by rwa [sq], hlt⟩

/-- **Lower bound for $W_c(k, 3 + \lceil \frac{(m-k)k}{k-1} \rceil)$ (Proposition 4.8,
lines 562–568)**: for all $3 \le k < m$,
$$W_c\left(k, 3 + \left\lceil \frac{(m - k) \cdot k}{k - 1} \right\rceil\right) > mk.$$ -/
theorem mul_lt_cyclicVanDerWaerden_of_lt {m k : ℕ} (hk : 3 ≤ k) (hkm : k < m) :
    m * k < Nat.cyclicVanDerWaerden (3 + ((m - k) * k + (k - 2)) / (k - 1)) k := by
  have : NeZero (m * k) := ⟨(Nat.mul_pos (by omega) (by omega)).ne'⟩
  exact lt_cyclicVanDerWaerden_of_cyclicChromaticNum_le hk (Nat.pos_of_ne_zero (by simp))
    (cyclicChromaticNum_mul_bounds_of_lt hk hkm).2

/-! ### 4. Section 5: Areas for Future Research -/

/-- **Pigeonhole lower bound for cyclic-interval transversals**: for $d, N \in \mathbb{Z}^+$, any
subset $C \subseteq \mathbb{Z}_N$ that intersects every $d$-element consecutive cyclic subset
$X_i = \mathrm{cyclicIntervalSet}\ N\ d\ i$ satisfies $N \le |C| \cdot d$ and
$\lceil N / d \rceil \le |C|$. -/
theorem ceil_div_le_card_of_inter_cyclicIntervalSet_nonempty {N d : ℕ} [NeZero N] (hd1 : 1 ≤ d)
    (C : Finset (ZMod N))
    (hinter : ∀ i : ZMod N, (cyclicIntervalSet N d i ∩ C).Nonempty) :
    N ≤ #C * d ∧ (N + d - 1) / d ≤ #C := by
  have hcov :
      (Finset.univ : Finset (ZMod N)) ⊆
        C.biUnion (fun c ↦ (Finset.range d).image (fun u : ℕ ↦ c - (u : ZMod N))) := by
    intro i _
    obtain ⟨c, hc⟩ := hinter i
    rcases Finset.mem_inter.mp hc with ⟨hci, hcC⟩
    rw [cyclicIntervalSet_def, Finset.mem_image] at hci
    rcases hci with ⟨u, hu, rfl⟩
    rw [Finset.mem_biUnion]
    refine ⟨i + (u : ZMod N), hcC, Finset.mem_image.mpr ⟨u, hu, by ring⟩⟩
  have hmul : N ≤ #C * d := by
    calc N = #(Finset.univ : Finset (ZMod N)) := (ZMod.card N).symm
      _ ≤ #(C.biUnion (fun c ↦ (Finset.range d).image (fun u : ℕ ↦ c - (u : ZMod N)))) :=
        Finset.card_le_card hcov
      _ ≤ ∑ _c ∈ C, #((Finset.range d).image (fun u : ℕ ↦ _c - (u : ZMod N))) :=
        Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ C, d := by
        apply Finset.sum_le_sum
        intro c _
        exact Finset.card_image_le.trans (by simp)
      _ = #C * d := by simp
  refine ⟨hmul, ?_⟩
  rw [Nat.div_le_iff_le_mul_add_pred hd1]
  have hmul' : N ≤ d * #C := by rwa [mul_comm]
  omega

/-- The set $C = \{d - 1, d, \ldots, N - 1\} = \mathrm{tailIntervalSet}\ N\ d$ has cardinality
$|C| = N - d + 1 \ge \lceil N / d \rceil$. -/
theorem ceil_div_le_card_tailIntervalSet {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    #(tailIntervalSet N d) = N - d + 1 ∧ (N + d - 1) / d ≤ #(tailIntervalSet N d) := by
  have : NeZero N := ⟨by omega⟩
  have hcard : #(tailIntervalSet N d) = N - d + 1 := by
    rw [tailIntervalSet_def, Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hu₁ hu₂
      have hval := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  refine ⟨hcard, ?_⟩
  exact (ceil_div_le_card_of_inter_cyclicIntervalSet_nonempty hd1 (tailIntervalSet N d)
    (fun i ↦ cyclicIntervalSet_inter_tailIntervalSet_nonempty hd1 hdN i)).2

/-- **Conjecture 5.1**: the conjectured formula
$D(mk, nk) = \{1 \le g \le m : g \mid nk\}$ for the set of GCDs $\gcd(d, nk)$ of common differences
of $nk$-term cyclic arithmetic progressions mod $mk$. -/
def Conjecture5_1Statement (m n k : ℕ) : Prop :=
  commonDiffGcdSet (m * k) (n * k) = (Finset.Icc 1 m).filter (fun g ↦ g ∣ n * k)

theorem conjecture5_1Statement_def (m n k : ℕ) :
    Conjecture5_1Statement m n k =
      (commonDiffGcdSet (m * k) (n * k) = (Finset.Icc 1 m).filter (fun g ↦ g ∣ n * k)) := by rfl

/-- When $n = 1$ ($m \in \mathbb{Z}^+$, $k \ge 3$), `Conjecture5_1Statement m 1 k` holds by
`commonDiffGcdSet_mul`. -/
theorem conjecture5_1_of_n_eq_one {m k : ℕ} (hm : 0 < m) (hk : 3 ≤ k) :
    Conjecture5_1Statement m 1 k := by
  rw [conjecture5_1Statement_def, one_mul, commonDiffGcdSet_mul hm hk]

/-- General necessary condition on elements of $D(mk, nk)$ for $m, n, k \in \mathbb{Z}^+$: every
$g \in D(mk, nk)$ satisfies $1 \le g$, $g \mid nk$, and $\gcd(g, k) \le \lfloor m / n \rfloor$. -/
theorem mem_commonDiffGcdSet_mul_mul_imp {m n k g : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (hg : g ∈ commonDiffGcdSet (m * k) (n * k)) :
    1 ≤ g ∧ g ∣ n * k ∧ Nat.gcd g k ≤ m / n := by
  rcases mem_commonDiffGcdSet_iff.mp hg with ⟨d, ⟨A, hA⟩, rfl⟩
  have hd0 : 0 < d := (isCyclicArithProgWithDiff_iff.mp hA).1
  have hle_div := le_div_gcd_of_isCyclicArithProgWithDiff (Nat.mul_pos hm hk) hA
  have hgcd_pos : 0 < Nat.gcd (m * k) d := Nat.gcd_pos_of_pos_right (m * k) hd0
  have hmul_le : n * k * Nat.gcd (m * k) d ≤ m * k :=
    (Nat.le_div_iff_mul_le hgcd_pos).mp hle_div
  have hdvd_gk : Nat.gcd (Nat.gcd d (n * k)) k ∣ Nat.gcd (m * k) d := by
    refine Nat.dvd_gcd ?_ ?_
    · exact (Nat.gcd_dvd_right _ k).trans (dvd_mul_left k m)
    · exact (Nat.gcd_dvd_left _ k).trans (Nat.gcd_dvd_left d (n * k))
  have hgk_le : Nat.gcd (Nat.gcd d (n * k)) k ≤ Nat.gcd (m * k) d :=
    Nat.le_of_dvd hgcd_pos hdvd_gk
  have hgk_mul : n * Nat.gcd (Nat.gcd d (n * k)) k ≤ m := by
    have h1 : (n * Nat.gcd (Nat.gcd d (n * k)) k) * k ≤ m * k := by
      calc (n * Nat.gcd (Nat.gcd d (n * k)) k) * k
          = n * k * Nat.gcd (Nat.gcd d (n * k)) k := by ring
        _ ≤ n * k * Nat.gcd (m * k) d := Nat.mul_le_mul_left (n * k) hgk_le
        _ ≤ m * k := hmul_le
    exact Nat.le_of_mul_le_mul_right h1 hk
  refine ⟨Nat.gcd_pos_of_pos_left (n * k) hd0, Nat.gcd_dvd_right d (n * k), ?_⟩
  rw [Nat.le_div_iff_mul_le hn]
  linarith

/-- **Counterexample to Conjecture 5.1 for $n > 1$**: at $m = 3, n = 2, k = 2$ ($m > n > 0$ and
$nk = 4 \ge 3$), $D(6, 4) = \{1\}$ whereas $\{1 \le g \le 3 : g \mid 4\} = \{1, 2\}$, so
`¬ Conjecture5_1Statement 3 2 2`. -/
theorem not_conjecture5_1_three_two_two :
    2 ∉ commonDiffGcdSet (3 * 2) (2 * 2) ∧
    2 ∈ (Finset.Icc 1 3).filter (fun g ↦ g ∣ 2 * 2) ∧
    ¬ Conjecture5_1Statement 3 2 2 := by
  have hnot2 : 2 ∉ commonDiffGcdSet (3 * 2) (2 * 2) := by
    intro hmem
    have hcond :=
      mem_commonDiffGcdSet_mul_mul_imp (m := 3) (n := 2) (k := 2) (g := 2)
        (by decide) (by decide) (by decide) hmem
    revert hcond
    decide
  have hmem2 : 2 ∈ (Finset.Icc 1 3).filter (fun g ↦ g ∣ 2 * 2) := by decide
  refine ⟨hnot2, hmem2, fun hEq ↦ hnot2 ?_⟩
  rw [conjecture5_1Statement_def] at hEq
  rwa [hEq]

end Papers.arxiv_2509_07926

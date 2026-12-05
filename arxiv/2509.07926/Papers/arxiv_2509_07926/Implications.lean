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

public import Papers.arxiv_2509_07926.Chromatic

/-!
# Truncated Set $F^k$, AP-Freeness of Alternating Parts, and Proposition 4.3

Formalizes the truncated set $F^k = \{x \in F : x.\mathrm{val} < k^2\} \subseteq \mathbb{Z}_{mk}$,
the value-preserving lift $\mathbb{Z}_{k^2} \hookrightarrow \mathbb{Z}_{mk}$ for $m \ge k \ge 3$,
the proof that neither $F^{k'}$ nor $F^{k''}$ (and for $m = k$, neither $F'$ nor $F''$) contains any
$k$-term cyclic arithmetic progression mod $mk$, and Proposition 4.3 (`\label{prop:4.2new}`:
$2 \le \chi(k^2, k) \le 3$) of Benjamin Liber, *On the Independence Numbers of the Cyclic Van der
Waerden Hypergraphs* (`arXiv:2509.07926v2`).

## Main declarations

- `Papers.arxiv_2509_07926.constructedFTrunc`, `Papers.arxiv_2509_07926.liftZModSq`:
  the truncated set $F^k = \{x \in F : x.\mathrm{val} < k^2\} \subseteq \mathbb{Z}_{mk}$ and the
  value-preserving lift $\mathbb{Z}_{k^2} \hookrightarrow \mathbb{Z}_{mk}$ for $m \ge k$.
- `Papers.arxiv_2509_07926.commonDiffGcdSet_mul_eq_self_of_le`,
  `Papers.arxiv_2509_07926.blockMaxDivisor_eq_self_of_le`:
  $D(mk, k) = D(k^2, k)$ and equality of block divisors for $3 \le k \le m$.
- `Papers.arxiv_2509_07926.eq_one_of_subset_constructedFTrunc_of_even`:
  any $k$-term cyclic arithmetic progression in $F^k$ ($m \ge k = 2h \ge 6$) with $1 \le d \le mk/2$
  and $\gcd(d, k) = 1$ has common difference $d = 1$.
- `Papers.arxiv_2509_07926.exists_mem_altParts_of_subset_constructedFTrunc`,
  `Papers.arxiv_2509_07926.isAPFree_altPartFirst_constructedFTrunc`,
  `Papers.arxiv_2509_07926.isAPFree_altPartSecond_constructedFTrunc`,
  `Papers.arxiv_2509_07926.isAPFree_altPartFirst_constructedF_sq`,
  `Papers.arxiv_2509_07926.isAPFree_altPartSecond_constructedF_sq`:
  neither $F^{k'}$ nor $F^{k''}$ (and for $m = k$, neither $F'$ nor $F''$) contains any $k$-term
  cyclic arithmetic progression mod $mk$.
- `Papers.arxiv_2509_07926.cyclicChromaticNum_sq_bounds`:
  Proposition 4.3, $2 \le \chi(k^2, k) \le 3$ for $k \ge 3$.

## Source correspondence

- `\label{prop:4.2new}` (lines 503–515): `isAPFree_altPartFirst_constructedF_sq`,
  `isAPFree_altPartSecond_constructedF_sq`, `cyclicChromaticNum_sq_bounds`.
- Proof of Lemma 4.4 & Proposition 4.5 (lines 525, 535): `commonDiffGcdSet_mul_eq_self_of_le`,
  `constructedFTrunc`, `isAPFree_altPartFirst_constructedFTrunc`,
  `isAPFree_altPartSecond_constructedFTrunc`.

## Formalization Notes

None in this module (see `Papers/arxiv_2509_07926/VanDerWaerdenBounds.lean` for Lemma 4.4).
-/

public section

open scoped Finset

namespace Papers.arxiv_2509_07926

/-! ### 1. Truncated Set $F^k$ and Lift from $\mathbb{Z}_{k^2}$ to $\mathbb{Z}_{mk}$ -/

/-- The truncated subset
$F^k := \{x \in \mathrm{constructedF}(m, k) : x.\mathrm{val} < k^2\} \subseteq \mathbb{Z}_{mk}$
defined in the proof of Proposition 4.5 (line 535). When $m = k$,
$F^k = \mathrm{constructedF}(k, k)$. -/
noncomputable def constructedFTrunc (m k : ℕ) : Finset (ZMod (m * k)) :=
  (constructedF m k).filter (fun x ↦ x.val < k * k)

theorem constructedFTrunc_def (m k : ℕ) :
    constructedFTrunc m k = (constructedF m k).filter (fun x ↦ x.val < k * k) := by rfl

@[simp]
theorem mem_constructedFTrunc_iff {m k : ℕ} {x : ZMod (m * k)} :
    x ∈ constructedFTrunc m k ↔ x ∈ constructedF m k ∧ x.val < k * k :=
  Finset.mem_filter

/-- When $m = k > 0$, `constructedFTrunc k k` coincides with `constructedF k k`. -/
@[simp]
theorem constructedFTrunc_self {k : ℕ} (hk : 0 < k) :
    constructedFTrunc k k = constructedF k k := by
  have : NeZero (k * k) := ⟨(Nat.mul_pos hk hk).ne'⟩
  ext x
  simp [x.val_lt]

/-- For $3 \le k \le m$, $D(mk, k) = D(k^2, k)$ (proof of Lemma 4.4, line 525). -/
theorem commonDiffGcdSet_mul_eq_self_of_le {m k : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m) :
    commonDiffGcdSet (m * k) k = commonDiffGcdSet (k * k) k := by
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  ext g
  rw [mem_commonDiffGcdSet_mul_iff hm0 hk, mem_commonDiffGcdSet_mul_iff hk0 hk]
  refine ⟨fun ⟨hg1, _, hgdvd⟩ ↦ ⟨hg1, Nat.le_of_dvd hk0 hgdvd, hgdvd⟩,
    fun ⟨hg1, hgk, hgdvd⟩ ↦ ⟨hg1, hgk.trans hkm, hgdvd⟩⟩

/-- For $3 \le k \le m$ and any $t \in \mathbb{N}$,
$\mathrm{blockMaxDivisor}(m, k, t) = \mathrm{blockMaxDivisor}(k, k, t)$. -/
theorem blockMaxDivisor_eq_self_of_le {m k t : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m) :
    blockMaxDivisor m k t = blockMaxDivisor k k t := by
  rw [blockMaxDivisor_def, blockMaxDivisor_def, commonDiffGcdSet_mul_eq_self_of_le hk hkm]

/-- The value-preserving inclusion $\mathbb{Z}_{k^2} \to \mathbb{Z}_{mk}$ sending $x$ to
$(x.\mathrm{val} : \mathbb{Z}_{mk})$. -/
def liftZModSq (m k : ℕ) (x : ZMod (k * k)) : ZMod (m * k) :=
  (x.val : ZMod (m * k))

theorem liftZModSq_def (m k : ℕ) (x : ZMod (k * k)) :
    liftZModSq m k x = (x.val : ZMod (m * k)) := by rfl

@[simp]
theorem val_liftZModSq {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (x : ZMod (k * k)) :
    (liftZModSq m k x).val = x.val := by
  have : NeZero (k * k) := ⟨(Nat.mul_pos hk hk).ne'⟩
  have : NeZero (m * k) := ⟨(Nat.mul_pos (lt_of_lt_of_le hk hkm) hk).ne'⟩
  rw [liftZModSq_def]
  exact ZMod.val_natCast_of_lt (lt_of_lt_of_le x.val_lt (Nat.mul_le_mul_right k hkm))

theorem liftZModSq_injective {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    Function.Injective (liftZModSq m k) := by
  have : NeZero (k * k) := ⟨(Nat.mul_pos hk hk).ne'⟩
  intro x y hxy
  apply ZMod.val_injective
  have hval := congrArg ZMod.val hxy
  rwa [val_liftZModSq hk hkm, val_liftZModSq hk hkm] at hval

/-- For $3 \le k \le m$, `constructedFTrunc m k` is the image of `constructedF k k` under
`liftZModSq m k`. -/
theorem constructedFTrunc_eq_image_liftZModSq {m k : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m) :
    constructedFTrunc m k = (constructedF k k).image (liftZModSq m k) := by
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  have : NeZero (k * k) := ⟨(Nat.mul_pos hk0 hk0).ne'⟩
  have : NeZero (m * k) := ⟨(Nat.mul_pos hm0 hk0).ne'⟩
  ext y
  simp only [mem_constructedFTrunc_iff, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨hyF, hylt⟩
    let x : ZMod (k * k) := (y.val : ZMod (k * k))
    have hx_val : x.val = y.val := ZMod.val_natCast_of_lt hylt
    refine ⟨x, ?_, ?_⟩
    · rw [mem_constructedF_iff_val_mod hk0 hk, hx_val,
        ← blockMaxDivisor_eq_self_of_le hk hkm]
      exact (mem_constructedF_iff_val_mod hm0 hk y).mp hyF
    · apply ZMod.val_injective
      rw [val_liftZModSq hk0 hkm, hx_val]
  · rintro ⟨x, hxF, rfl⟩
    rw [mem_constructedF_iff_val_mod hm0 hk, val_liftZModSq hk0 hkm,
      blockMaxDivisor_eq_self_of_le hk hkm]
    exact ⟨(mem_constructedF_iff_val_mod hk0 hk x).mp hxF, x.val_lt⟩

/-- `rankInFinset` is preserved under `liftZModSq m k` ($0 < k \le m$). -/
theorem rankInFinset_image_liftZModSq {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (S : Finset (ZMod (k * k))) (x : ZMod (k * k)) :
    rankInFinset (S.image (liftZModSq m k)) (liftZModSq m k x) = rankInFinset S x := by
  rw [rankInFinset_def, rankInFinset_def]
  have heq :
      (S.image (liftZModSq m k)).filter (fun y ↦ y.val < (liftZModSq m k x).val) =
        (S.filter (fun z ↦ z.val < x.val)).image (liftZModSq m k) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨z, hzS, rfl⟩, hlt⟩
      rw [val_liftZModSq hk hkm, val_liftZModSq hk hkm] at hlt
      exact ⟨z, ⟨hzS, hlt⟩, rfl⟩
    · rintro ⟨z, ⟨hzS, hlt⟩, rfl⟩
      rw [val_liftZModSq hk hkm, val_liftZModSq hk hkm]
      exact ⟨⟨z, hzS, rfl⟩, hlt⟩
  rw [heq, Finset.card_image_of_injective _ (liftZModSq_injective hk hkm)]

/-- For $3 \le k \le m$ and $x \in \mathbb{Z}_{k^2}$, `liftZModSq m k x` lies in
`altPartFirst (constructedFTrunc m k) k` (resp. `altPartSecond`) if and only if $x$ lies in
`altPartFirst (constructedF k k) k` (resp. `altPartSecond`). -/
theorem liftZModSq_mem_altPartFirst_iff {m k : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m)
    (x : ZMod (k * k)) :
    liftZModSq m k x ∈ altPartFirst (constructedFTrunc m k) k ↔
      x ∈ altPartFirst (constructedF k k) k := by
  have hk0 : 0 < k := by omega
  have hmem_iff : liftZModSq m k x ∈ (constructedF k k).image (liftZModSq m k) ↔
      x ∈ constructedF k k :=
    ⟨fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨y, hy, hEq⟩
      exact liftZModSq_injective hk0 hkm hEq ▸ hy,
     fun hx ↦ Finset.mem_image_of_mem _ hx⟩
  rw [altPartFirst_def, altPartFirst_def, Finset.mem_filter, Finset.mem_filter,
    constructedFTrunc_eq_image_liftZModSq hk hkm, hmem_iff,
    rankInFinset_image_liftZModSq hk0 hkm]

theorem liftZModSq_mem_altPartSecond_iff {m k : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m)
    (x : ZMod (k * k)) :
    liftZModSq m k x ∈ altPartSecond (constructedFTrunc m k) k ↔
      x ∈ altPartSecond (constructedF k k) k := by
  have hk0 : 0 < k := by omega
  have hmem_iff : liftZModSq m k x ∈ (constructedF k k).image (liftZModSq m k) ↔
      x ∈ constructedF k k :=
    ⟨fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨y, hy, hEq⟩
      exact liftZModSq_injective hk0 hkm hEq ▸ hy,
     fun hx ↦ Finset.mem_image_of_mem _ hx⟩
  rw [altPartSecond_def, altPartSecond_def, Finset.mem_filter, Finset.mem_filter,
    constructedFTrunc_eq_image_liftZModSq hk hkm, hmem_iff,
    rankInFinset_image_liftZModSq hk0 hkm]

/-! ### 2. Structure of Cyclic Progressions in $F^k$ and Proposition 4.3 -/

/-- Any element $x \in \mathrm{constructedFTrunc}(m, k)$ ($3 \le k \le m$) with
$x.\mathrm{val} \bmod k < k - k / 2$ lies in the top block $x.\mathrm{val} / k = k - 1$, so
$x.\mathrm{val} = k * (k - 1) + x.\mathrm{val} \bmod k \ge k^2 - k$. -/
theorem div_eq_sub_one_of_mem_constructedFTrunc_of_mod_lt {m k : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m)
    {x : ZMod (m * k)} (hx : x ∈ constructedFTrunc m k) (hmod : x.val % k < k - k / 2) :
    x.val / k = k - 1 ∧ x.val = k * (k - 1) + x.val % k ∧ k * k - k ≤ x.val := by
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  rcases mem_constructedFTrunc_iff.mp hx with ⟨hxF, hxlt⟩
  have hF_mod := (mem_constructedF_iff_val_mod hm0 hk x).mp hxF
  have hdiv_lt : x.val / k < k := Nat.div_lt_of_lt_mul hxlt
  have hdiv_eq : x.val / k = k - 1 := by
    by_contra hne
    have hlt_k : x.val / k + 1 < k := by omega
    have hle_half := (two_mul_blockMaxDivisor_le_of_lt hm0 hk (Nat.le_add_left 1 _) hlt_k).2
    omega
  have hdiv_mod : k * (x.val / k) + x.val % k = x.val := Nat.div_add_mod x.val k
  have hval_eq : x.val = k * (k - 1) + x.val % k := by
    rw [← hdiv_eq, hdiv_mod]
  have hkk : k * (k - 1) = k * k - k := by
    calc k * (k - 1) = k * k - k * 1 := Nat.mul_sub_left_distrib k k 1
      _ = k * k - k := by rw [mul_one]
  exact ⟨hdiv_eq, hval_eq, by omega⟩

/-- For $3 \le k \le m$ and $r < k - k / 2$, at most one element of `constructedFTrunc m k` can have
remainder $r$ modulo $k$. -/
theorem card_filter_mod_eq_le_one_of_subset_constructedFTrunc {m k r : ℕ}
    {A : Finset (ZMod (m * k))} (hk : 3 ≤ k) (hkm : k ≤ m) (hsub : A ⊆ constructedFTrunc m k)
    (hr : r < k - k / 2) :
    #(A.filter (fun x ↦ x.val % k = r)) ≤ 1 := by
  have hk0 : 0 < k := by omega
  have : NeZero (m * k) := ⟨(Nat.mul_pos (lt_of_lt_of_le hk0 hkm) hk0).ne'⟩
  rw [Finset.card_le_one_iff]
  intro x y hx hy
  rcases Finset.mem_filter.mp hx with ⟨hxA, hxr⟩
  rcases Finset.mem_filter.mp hy with ⟨hyA, hyr⟩
  have hx_eq := (div_eq_sub_one_of_mem_constructedFTrunc_of_mod_lt hk hkm (hsub hxA)
    (by omega)).2.1
  have hy_eq := (div_eq_sub_one_of_mem_constructedFTrunc_of_mod_lt hk hkm (hsub hyA)
    (by omega)).2.1
  apply ZMod.val_injective
  omega

/-- If $A \subseteq \mathrm{constructedFTrunc}(m, k)$ ($3 \le k \le m$) is a $k$-term cyclic
arithmetic progression mod $mk$ with common difference $d$ satisfying $k \mid d$, then $A$ contains
$(\mathrm{constructedFZero}\ k\ k).\mathrm{image}(\mathrm{liftZModSq}\ m\ k)$ and therefore
intersects both `altPartFirst (constructedFTrunc m k) k` and
`altPartSecond (constructedFTrunc m k) k`. -/
theorem exists_mem_altParts_of_dvd_of_subset_constructedFTrunc {m k d : ℕ}
    {A : Finset (ZMod (m * k))} (hk : 3 ≤ k) (hkm : k ≤ m)
    (hA : IsCyclicArithProgWithDiff (m * k) k A d) (hsub : A ⊆ constructedFTrunc m k)
    (hdvd : k ∣ d) :
    (∃ x ∈ A, x ∈ altPartFirst (constructedFTrunc m k) k) ∧
    (∃ y ∈ A, y ∈ altPartSecond (constructedFTrunc m k) k) := by
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  have : NeZero (k * k) := ⟨(Nat.mul_pos hk0 hk0).ne'⟩
  have : NeZero (m * k) := ⟨(Nat.mul_pos hm0 hk0).ne'⟩
  have hmod_const : ∀ x ∈ A, ∀ y ∈ A, x.val % k = y.val % k := by
    rcases isCyclicArithProgWithDiff_iff.mp hA with ⟨_, _, _, a, rfl⟩
    intro x hx y hy
    rw [val_mod_eq_of_mem_cyclicArithProgSet_of_dvd (dvd_mul_left k m) hdvd hx,
      val_mod_eq_of_mem_cyclicArithProgSet_of_dvd (dvd_mul_left k m) hdvd hy]
  have hcardA : #A = k := (isCyclicArithProgWithDiff_iff.mp hA).2.2.1
  -- The quotient map `x ↦ x.val / k` maps `A` injectively into `Finset.range k`, hence
  -- surjectively.
  have hinj_div : Set.InjOn (fun x : ZMod (m * k) ↦ x.val / k) (A : Set (ZMod (m * k))) := by
    intro x hx y hy hdiv
    dsimp at hdiv
    have hmod := hmod_const x hx y hy
    have hdx : k * (x.val / k) + x.val % k = x.val := Nat.div_add_mod x.val k
    have hdy : k * (y.val / k) + y.val % k = y.val := Nat.div_add_mod y.val k
    have hmul : k * (x.val / k) = k * (y.val / k) := by rw [hdiv]
    apply ZMod.val_injective
    omega
  have himg_sub : A.image (fun x ↦ x.val / k) ⊆ Finset.range k := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨x, hxA, rfl⟩
    rw [Finset.mem_range]
    exact Nat.div_lt_of_lt_mul (mem_constructedFTrunc_iff.mp (hsub hxA)).2
  have himg_eq : A.image (fun x ↦ x.val / k) = Finset.range k := by
    apply Finset.eq_of_subset_of_card_le himg_sub
    rw [Finset.card_image_of_injOn hinj_div, hcardA, Finset.card_range]
  -- At quotient `0`, `blockMaxDivisor m k 1 = 1` forces `x₀.val % k = k - 1`.
  have h0_mem : 0 ∈ A.image (fun x ↦ x.val / k) := by
    rw [himg_eq, Finset.mem_range]
    exact hk0
  rcases Finset.mem_image.mp h0_mem with ⟨x₀, hx₀A, hx₀_div⟩
  have hx₀_mod : x₀.val % k = k - 1 := by
    have hF := (mem_constructedF_iff_val_mod hm0 hk x₀).mp
      (mem_constructedFTrunc_iff.mp (hsub hx₀A)).1
    have hb1 : blockMaxDivisor m k 1 = 1 := by
      obtain ⟨_, hge1, hle1, _, _⟩ := blockMaxDivisor_mem_and_le hm0 hk le_rfl
      omega
    rw [hx₀_div, zero_add, hb1] at hF
    have hlt : x₀.val % k < k := Nat.mod_lt x₀.val hk0
    omega
  -- Every element of `constructedFZero k k` lifts into `A`.
  have hF0_sub : ∀ z ∈ constructedFZero k k, liftZModSq m k z ∈ A := by
    intro z hz
    rw [constructedFZero_def, mem_constructedFRow_iff] at hz
    rcases hz with ⟨t, ht1, htk, rfl⟩
    have hprops := val_mul_sub_natCast ht1 htk le_rfl (by omega : 1 ≤ k)
    have hq_mem : t - 1 ∈ A.image (fun x ↦ x.val / k) := by
      rw [himg_eq, Finset.mem_range]
      omega
    rcases Finset.mem_image.mp hq_mem with ⟨x, hxA, hx_div⟩
    have hx_mod : x.val % k = k - 1 := (hmod_const x hxA x₀ hx₀A).trans hx₀_mod
    have hzx_eq :
        liftZModSq m k (((t * k : ℕ) : ZMod (k * k)) - ((1 : ℕ) : ZMod (k * k))) = x := by
      apply ZMod.val_injective
      rw [val_liftZModSq hk0 hkm, hprops.1]
      have hdx : k * (x.val / k) + x.val % k = x.val := Nat.div_add_mod x.val k
      have hmul : k * (x.val / k) = k * (t - 1) := by rw [hx_div]
      have htk_eq : t * k = k * (t - 1) + k := by
        calc t * k = (t - 1 + 1) * k := by rw [Nat.sub_add_cancel ht1]
          _ = k * (t - 1) + k := by ring
      omega
    rwa [hzx_eq]
  obtain ⟨⟨z₁, hz₁F0, hz₁_p1⟩, ⟨z₂, hz₂F0, hz₂_p2⟩⟩ :=
    exists_mem_constructedFZero_altPartFirst_and_altPartSecond hk
  refine ⟨⟨liftZModSq m k z₁, hF0_sub z₁ hz₁F0,
      (liftZModSq_mem_altPartFirst_iff hk hkm z₁).mpr hz₁_p1⟩,
    ⟨liftZModSq m k z₂, hF0_sub z₂ hz₂F0,
      (liftZModSq_mem_altPartSecond_iff hk hkm z₂).mpr hz₂_p2⟩⟩

/-- For $3 \le k \le m$ and $r < k$, the element of $\mathbb{Z}_{mk}$ with representative value
$k^2 - k + r$ (in the top block $t = k$ of $F^k$) belongs to `constructedFTrunc m k` and has rank
$(\sum_{s=1}^{k-1} \mathrm{blockMaxDivisor}(k, k, s)) + r$ in `constructedFTrunc m k`. -/
theorem mem_and_rankInFinset_constructedFTrunc_top {m k r : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m)
    (hr : r < k) :
    ((k * (k - 1) + r : ℕ) : ZMod (m * k)) ∈ constructedFTrunc m k ∧
    rankInFinset (constructedFTrunc m k) ((k * (k - 1) + r : ℕ) : ZMod (m * k)) =
      (∑ s ∈ Finset.Icc 1 (k - 1), blockMaxDivisor k k s) + r := by
  have hk0 : 0 < k := by omega
  set α := k - r
  have hα1 : 1 ≤ α := by omega
  have hαk : α ≤ k := by omega
  have hbk : blockMaxDivisor k k k = k := by
    have hmem : k ∈ commonDiffGcdSet (k * k) k :=
      (mem_commonDiffGcdSet_mul_iff hk0 hk).mpr ⟨by omega, le_rfl, dvd_rfl⟩
    have hle := (blockMaxDivisor_mem_and_le hk0 hk hk0).2.2.1
    have hge := le_blockMaxDivisor hmem le_rfl
    omega
  let z : ZMod (k * k) := ((k * k : ℕ) : ZMod (k * k)) - (α : ZMod (k * k))
  have hz_val : z.val = k * (k - 1) + r := by
    have h1 := (val_mul_sub_natCast hk0 le_rfl hα1 hαk).1
    have hkk : k * k = k * (k - 1) + k := by
      calc k * k = k * (k - 1 + 1) := by rw [Nat.sub_add_cancel hk0]
        _ = k * (k - 1) + k := by ring
    dsimp [z]
    omega
  have hlift_eq : liftZModSq m k z = ((k * (k - 1) + r : ℕ) : ZMod (m * k)) := by
    rw [liftZModSq_def, hz_val]
  have hz_F : z ∈ constructedF k k :=
    (mul_sub_natCast_mem_constructedF_iff hk0 hk hk0 le_rfl hα1 hαk).mpr (by omega)
  have hz_rank :
      rankInFinset (constructedF k k) z =
        (∑ s ∈ Finset.Icc 1 (k - 1), blockMaxDivisor k k s) + r := by
    have hrk := rankInFinset_constructedF_mul_sub hk0 hk hk0 le_rfl hα1 (by omega)
    dsimp [z]
    rw [hrk, hbk]
    omega
  rw [← hlift_eq, constructedFTrunc_eq_image_liftZModSq hk hkm,
    rankInFinset_image_liftZModSq hk0 hkm]
  exact ⟨Finset.mem_image_of_mem _ hz_F, hz_rank⟩

/-- In `ZMod N` ($N > 0$), if $d < N$, then $(x + (d : \mathrm{ZMod}\ N)).\mathrm{val}$ is either
$x.\mathrm{val} + d$ (when $x.\mathrm{val} + d < N$) or $x.\mathrm{val} + d - N$ (when
$N \le x.\mathrm{val} + d$). -/
private lemma val_add_natCast_choice {N d : ℕ} [NeZero N] (hd : d < N) (x : ZMod N) :
    (x.val + d < N ∧ (x + (d : ZMod N)).val = x.val + d) ∨
    (N ≤ x.val + d ∧ (x + (d : ZMod N)).val + N = x.val + d) := by
  have hx : x.val < N := x.val_lt
  have hcast : x + (d : ZMod N) = ((x.val + d : ℕ) : ZMod N) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    push_cast
    rfl
  by_cases hlt : x.val + d < N
  · left
    refine ⟨hlt, ?_⟩
    rw [hcast, ZMod.val_natCast_of_lt hlt]
  · right
    have hge : N ≤ x.val + d := by omega
    refine ⟨hge, ?_⟩
    have hsub_lt : x.val + d - N < N := by omega
    have hmod : (x.val + d) % N = x.val + d - N := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt]
    rw [hcast, ZMod.val_natCast, hmod]
    omega

/-- **Uniqueness of step $d = 1$ for even $k = 2h \ge 6$**: if $m \ge k = 2h$ with $h \ge 3$,
$1 \le d$, $2 * d \le m * k$, $\gcd(d, k) = 1$, and
$\mathrm{cyclicArithProgSet}(mk, k, a, d) \subseteq \mathrm{constructedFTrunc}(m, k)$, then
$d = 1$. -/
theorem eq_one_of_subset_constructedFTrunc_of_even {m k h d : ℕ} {a : ZMod (m * k)}
    (hh3 : 3 ≤ h) (hk_eq : k = 2 * h) (hkm : k ≤ m) (hd1 : 1 ≤ d) (hd_half : 2 * d ≤ m * k)
    (hcop : Nat.Coprime d k)
    (hsub : cyclicArithProgSet (m * k) k a d ⊆ constructedFTrunc m k) :
    d = 1 := by
  have hk : 3 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  have hmk_pos : 0 < m * k := Nat.mul_pos hm0 hk0
  have : NeZero (m * k) := ⟨hmk_pos.ne'⟩
  have hkk_le_mk : k * k ≤ m * k := Nat.mul_le_mul_right k hkm
  have hd_lt_mk : d < m * k := by omega
  let x : ℕ → ZMod (m * k) := fun i ↦ a + i • (d : ZMod (m * k))
  have hx_mem : ∀ i < k, x i ∈ constructedFTrunc m k := by
    intro i hi
    apply hsub
    exact mem_cyclicArithProgSet_iff.mpr ⟨⟨i, hi⟩, rfl⟩
  have hx_lo : ∀ i < k, k - 1 ≤ (x i).val := fun i hi ↦
    val_ge_sub_one_of_mem_constructedF hm0 hk (mem_constructedFTrunc_iff.mp (hx_mem i hi)).1
  have hx_hi : ∀ i < k, (x i).val < k * k := fun i hi ↦
    (mem_constructedFTrunc_iff.mp (hx_mem i hi)).2
  have hx_succ : ∀ i : ℕ, x (i + 1) = x i + (d : ZMod (m * k)) := by
    intro i
    dsimp [x]
    rw [succ_nsmul, add_assoc]
  have hx_mod_step : ∀ i : ℕ, (x i).val % k = (a.val + i * d) % k := by
    intro i
    have hcast : x i = ((a.val + i * d : ℕ) : ZMod (m * k)) := by
      dsimp [x]
      conv_lhs => rw [← ZMod.natCast_zmod_val a, nsmul_eq_mul]
      push_cast
      rfl
    rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_left k m)]
  have hx_top_of_mod_lt : ∀ i < k, (x i).val % k < h →
      (x i).val = k * (k - 1) + (x i).val % k ∧ k * k - k ≤ (x i).val := by
    intro i hi hmod
    have h1 := div_eq_sub_one_of_mem_constructedFTrunc_of_mod_lt hk hkm (hx_mem i hi) (by omega)
    exact ⟨h1.2.1, h1.2.2⟩
  -- For any `r < k`, there is a unique `i < k` with `(x i).val % k = r`.
  have hex_mod : ∀ r < k, ∃ i < k, (x i).val % k = r := by
    intro r hr
    have : NeZero k := ⟨hk0.ne'⟩
    let u : (ZMod k)ˣ := ZMod.unitOfCoprime d hcop
    let z : ZMod k := ((r : ZMod k) - (a.val : ZMod k)) * ↑u⁻¹
    refine ⟨z.val, z.val_lt, ?_⟩
    rw [hx_mod_step]
    have hz_eq : ((a.val + z.val * d : ℕ) : ZMod k) = (r : ZMod k) := by
      have hu : (↑u : ZMod k) = (d : ZMod k) := ZMod.coe_unitOfCoprime d hcop
      push_cast
      rw [ZMod.natCast_zmod_val, ← hu]
      simp [z, mul_assoc]
    have hval := congrArg ZMod.val hz_eq
    rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hr] at hval
  have hinj_mod : ∀ i₁ < k, ∀ i₂ < k, (x i₁).val % k = (x i₂).val % k → i₁ = i₂ := by
    intro i₁ hi₁ i₂ hi₂ hEq
    have : NeZero k := ⟨hk0.ne'⟩
    rw [hx_mod_step, hx_mod_step] at hEq
    have hcast : ((a.val + i₁ * d : ℕ) : ZMod k) = ((a.val + i₂ * d : ℕ) : ZMod k) := by
      apply ZMod.val_injective
      rwa [ZMod.val_natCast, ZMod.val_natCast]
    push_cast at hcast
    have hmul : (i₁ : ZMod k) * (d : ZMod k) = (i₂ : ZMod k) * (d : ZMod k) :=
      add_left_cancel hcast
    let u : (ZMod k)ˣ := ZMod.unitOfCoprime d hcop
    have hu : (↑u : ZMod k) = (d : ZMod k) := ZMod.coe_unitOfCoprime d hcop
    have hmul_u : ((i₁ : ZMod k) * ↑u) * ↑u⁻¹ = ((i₂ : ZMod k) * ↑u) * ↑u⁻¹ := by
      rw [hu, hmul]
    simp only [mul_assoc, Units.mul_inv, mul_one] at hmul_u
    have hval := congrArg ZMod.val hmul_u
    rwa [ZMod.val_natCast_of_lt hi₁, ZMod.val_natCast_of_lt hi₂] at hval
  -- Fact A: if `k^2 - k ≤ (x (i + 1)).val` ($i < k - 1$), no wrap occurs at step `i → i + 1`.
  have hFactA : ∀ i < k - 1, k * k - k ≤ (x (i + 1)).val → (x (i + 1)).val = (x i).val + d := by
    intro i hi htop
    rw [hx_succ]
    rcases val_add_natCast_choice hd_lt_mk (x i) with ⟨_, hEq⟩ | ⟨_, hWrap⟩
    · exact hEq
    · exfalso
      have hxi_hi : (x i).val < k * k := hx_hi i (by omega)
      rw [← hx_succ] at hWrap
      have h2k : 2 * k < k * k := by
        calc 2 * k < 6 * k := Nat.mul_lt_mul_of_pos_right (by omega) hk0
          _ ≤ k * k := Nat.mul_le_mul_right k (by omega)
      omega
  -- Fact B: if `d < k`, no step wraps around `m * k`, which forces `d = 1`.
  have hd_eq_one_of_lt_k : d < k → d = 1 := by
    intro hd_lt_k
    have hno_wrap : ∀ i < k - 1, (x (i + 1)).val = (x i).val + d := by
      intro i hi
      rw [hx_succ]
      rcases val_add_natCast_choice hd_lt_mk (x i) with ⟨_, hEq⟩ | ⟨_, hWrap⟩
      · exact hEq
      · exfalso
        have hxi_hi : (x i).val < k * k := hx_hi i (by omega)
        have hxi1_lo : k - 1 ≤ (x (i + 1)).val := hx_lo (i + 1) (by omega)
        rw [← hx_succ] at hWrap
        omega
    have hx_linear : ∀ i < k, (x i).val = (x 0).val + i * d := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        rw [hno_wrap i (by omega), ih (by omega)]
        ring
    obtain ⟨i₀, hi₀, hmod₀⟩ := hex_mod 0 hk0
    obtain ⟨i₁, hi₁, hmod₁⟩ := hex_mod 1 (by omega)
    have hval₀ : (x i₀).val = k * (k - 1) := by
      have h1 := (hx_top_of_mod_lt i₀ hi₀ (by omega)).1
      omega
    have hval₁ : (x i₁).val = k * (k - 1) + 1 := by
      have h1 := (hx_top_of_mod_lt i₁ hi₁ (by omega)).1
      omega
    have hlin₀ := hx_linear i₀ hi₀
    have hlin₁ := hx_linear i₁ hi₁
    have hsub_eq : (i₁ - i₀) * d = 1 := by
      rw [Nat.sub_mul]
      omega
    exact Nat.eq_one_of_mul_eq_one_left hsub_eq
  by_cases hd_lt_k : d < k
  · exact hd_eq_one_of_lt_k hd_lt_k
  -- Otherwise `k ≤ d ≤ m * k / 2`; derive a contradiction.
  exfalso
  have hk_le_d : k ≤ d := by omega
  have hno_consec_top : ∀ j < k - 1, ¬ (k * k - k ≤ (x j).val ∧ k * k - k ≤ (x (j + 1)).val) := by
    rintro j hj ⟨h1, h2⟩
    have hEq := hFactA j hj h2
    have hhi := hx_hi (j + 1) (by omega)
    omega
  have hno_consec_mod : ∀ j < k - 1, ¬ ((x j).val % k < h ∧ (x (j + 1)).val % k < h) := by
    rintro j hj ⟨h1, h2⟩
    exact hno_consec_top j hj
      ⟨(hx_top_of_mod_lt j (by omega) h1).2, (hx_top_of_mod_lt (j + 1) (by omega) h2).2⟩
  -- Fact C: for `k ≤ d`, every step starting from the top block wraps around `m * k`.
  have hFactC : ∀ i < k - 1, k * k - k ≤ (x i).val →
      (x (i + 1)).val + m * k = (x i).val + d := by
    intro i hi htop
    rw [hx_succ]
    rcases val_add_natCast_choice hd_lt_mk (x i) with ⟨_, hEq⟩ | ⟨_, hWrap⟩
    · exfalso
      have hhi := hx_hi (i + 1) (by omega)
      rw [← hx_succ] at hEq
      omega
    · exact hWrap
  -- Two-step lemma: if `x i` and `x (i + 2)` are both in the top block, then
  -- `(x (i + 2)).val + m * k = (x i).val + 2 * d`.
  have hTwoStep : ∀ i : ℕ, i + 2 < k → k * k - k ≤ (x i).val → k * k - k ≤ (x (i + 2)).val →
      (x (i + 2)).val + m * k = (x i).val + 2 * d := by
    intro i hi htop0 htop2
    have h1 := hFactC i (by omega) htop0
    have h2 : (x (i + 2)).val = (x (i + 1)).val + d := hFactA (i + 1) (by omega) htop2
    omega
  -- Analyze `rd = d % k`. Since `Coprime d (2 * h)` and `h ≥ 3`, `rd ≠ 0` and `rd ≠ h`.
  set rd := d % k
  have hrd_lt : rd < k := Nat.mod_lt d hk0
  have hrd_ne_zero : rd ≠ 0 := by
    intro h0
    have hdvd : k ∣ d := Nat.dvd_of_mod_eq_zero h0
    have hgk : Nat.gcd d k = k := Nat.gcd_eq_right hdvd
    have hg1 : Nat.gcd d k = 1 := hcop
    omega
  have hrd_ne_h : rd ≠ h := by
    intro hh
    have hdvd_d : h ∣ d := by
      have hdiv_mod : k * (d / k) + d % k = d := Nat.div_add_mod d k
      have hrd_def : d % k = h := hh
      refine ⟨2 * (d / k) + 1, ?_⟩
      calc d = k * (d / k) + d % k := hdiv_mod.symm
        _ = k * (d / k) + h := by rw [hrd_def]
        _ = (2 * h) * (d / k) + h := by nth_rw 1 [hk_eq]
        _ = h * (2 * (d / k) + 1) := by ring
    have hdvd_k : h ∣ k := ⟨2, by omega⟩
    have hdvd_one : h ∣ 1 := hcop ▸ Nat.dvd_gcd hdvd_d hdvd_k
    have hle1 : h ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hdvd_one
    omega
  have hstep_mod : ∀ i : ℕ, (x (i + 1)).val % k = ((x i).val % k + rd) % k := by
    intro i
    calc (x (i + 1)).val % k
        = (a.val + (i + 1) * d) % k := hx_mod_step (i + 1)
      _ = ((a.val + i * d) + d) % k := by rw [Nat.add_mul, one_mul, add_assoc]
      _ = ((a.val + i * d) % k + d % k) % k := Nat.add_mod _ _ _
      _ = ((x i).val % k + rd) % k := by rw [← hx_mod_step i]
  rcases lt_or_gt_of_ne hrd_ne_h with hrd_lt_h | hrd_gt_h
  · -- Subcase 1: `1 ≤ rd ≤ h - 1`.
    obtain ⟨i₀, hi₀, hmod₀⟩ := hex_mod 0 hk0
    have hi₀_eq : i₀ = k - 1 := by
      by_contra hne
      have hi₀_lt : i₀ < k - 1 := by omega
      have hnext : (x (i₀ + 1)).val % k < h := by
        rw [hstep_mod, hmod₀, zero_add, Nat.mod_eq_of_lt (by omega)]
        exact hrd_lt_h
      exact hno_consec_mod i₀ hi₀_lt ⟨by omega, hnext⟩
    have hrd_eq : rd = h - 1 := by
      by_contra hne
      have hrd_le : rd ≤ h - 2 := by omega
      obtain ⟨i₁, hi₁, hmod₁⟩ := hex_mod 1 (by omega)
      have hi₁_ne : i₁ ≠ k - 1 := by
        intro hEq
        have : (x i₁).val % k = (x i₀).val % k := by rw [hEq, hi₀_eq]
        omega
      have hi₁_lt : i₁ < k - 1 := by omega
      have hnext : (x (i₁ + 1)).val % k < h := by
        rw [hstep_mod, hmod₁, Nat.mod_eq_of_lt (by omega)]
        omega
      exact hno_consec_mod i₁ hi₁_lt ⟨by omega, hnext⟩
    -- Since `(x (k - 1)).val % k = 0` and `rd = h - 1`, `(x (k - 3)).val % k = 2` and
    -- `(x 0).val % k = h - 1`.
    have hx_km1_mod : (x (k - 1)).val % k = 0 := hi₀_eq ▸ hmod₀
    have hkm3_add : k - 3 + 1 + 1 = k - 1 := by omega
    have htwo_rd : (x (k - 1)).val % k = ((x (k - 3)).val % k + (rd + rd)) % k := by
      have h1 := hstep_mod (k - 3)
      have h2 := hstep_mod (k - 3 + 1)
      rw [hkm3_add] at h2
      rw [h2, h1, Nat.mod_add_mod, add_assoc]
    have hx_km3_mod : (x (k - 3)).val % k = 2 := by
      set r3 := (x (k - 3)).val % k
      have hr3_lt : r3 < k := Nat.mod_lt _ hk0
      have hsum_eq : rd + rd = k - 2 := by omega
      rw [hx_km1_mod, hsum_eq] at htwo_rd
      by_cases hlt : r3 + (k - 2) < k
      · have := Nat.mod_eq_of_lt hlt; omega
      · have hge : k ≤ r3 + (k - 2) := by omega
        have hsub_lt : r3 + (k - 2) - k < k := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at htwo_rd
        omega
    have hx0_mod : (x 0).val % k = h - 1 := by
      have hkm1_step : (x (k - 1)).val % k = ((x 0).val % k + (k - 1) * rd) % k := by
        calc (x (k - 1)).val % k
            = (a.val + (k - 1) * d) % k := hx_mod_step (k - 1)
          _ = (a.val % k + ((k - 1) * d) % k) % k := Nat.add_mod _ _ _
          _ = (a.val % k + ((k - 1) * (d % k)) % k) % k := by rw [Nat.mul_mod_mod]
          _ = ((x 0).val % k + (k - 1) * rd) % k := by
            have hx0 : (x 0).val % k = a.val % k := by
              simpa using hx_mod_step 0
            rw [hx0, Nat.add_mod_mod]
      have hprod : (k - 1) * rd = (h + 1) + (h - 2) * k := by
        set u := h - 2
        have h_u : h = u + 2 := by omega
        have hk_u : k = 2 * u + 4 := by omega
        have hk1_u : k - 1 = 2 * u + 3 := by omega
        have hrd_u : rd = u + 1 := by omega
        rw [hk1_u, hrd_u, h_u, hk_u]
        ring
      set r0 := (x 0).val % k
      have hr0_lt : r0 < k := Nat.mod_lt _ hk0
      rw [hx_km1_mod, hprod, ← add_assoc, Nat.add_mul_mod_self_right] at hkm1_step
      by_cases hlt : r0 + (h + 1) < k
      · have := Nat.mod_eq_of_lt hlt; omega
      · have hge : k ≤ r0 + (h + 1) := by omega
        have hsub_lt : r0 + (h + 1) - k < k := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at hkm1_step
        omega
    have htop_km1 := hx_top_of_mod_lt (k - 1) (by omega) (by omega)
    have htop_km3 := hx_top_of_mod_lt (k - 3) (by omega) (by omega)
    have htop_0 := hx_top_of_mod_lt 0 hk0 (by omega)
    have hkm3_2 : k - 3 + 2 = k - 1 := by omega
    have hts := hTwoStep (k - 3) (by omega) htop_km3.2 (by rw [hkm3_2]; exact htop_km1.2)
    rw [hkm3_2] at hts
    have hmk_eq : m * k = 2 * d + 2 := by omega
    -- In `ZMod (m * k)`, `x (k - 1) = x 0 + (k - 1) • d` and
    -- `(x 0).val = (x (k - 1)).val + (h - 1)`, so `m * k ∣ (k - 1) * d + (h - 1)`.
    have hdvd_span : m * k ∣ (k - 1) * d + (h - 1) := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hval_diff : (x 0).val = (x (k - 1)).val + (h - 1) := by omega
      have hcast0 : ((x 0).val : ZMod (m * k)) = x 0 := ZMod.natCast_zmod_val (x 0)
      have hcast_km1 : ((x (k - 1)).val : ZMod (m * k)) = x (k - 1) :=
        ZMod.natCast_zmod_val (x (k - 1))
      have hx_rel : x (k - 1) = x 0 + (k - 1) • (d : ZMod (m * k)) := by simp [x]
      have hcast_diff := congrArg (Nat.cast : ℕ → ZMod (m * k)) hval_diff
      push_cast at hcast_diff ⊢
      rw [hcast0, hcast_km1, hx_rel, nsmul_eq_mul] at hcast_diff
      linear_combination -hcast_diff
    have hpoly : 2 * ((k - 1) * d + (h - 1)) + k = (k - 1) * (m * k) := by
      rw [hmk_eq]
      have hmul : (k - 1) * (2 * d + 2) = 2 * ((k - 1) * d) + 2 * (k - 1) := by ring
      rw [hmul]
      omega
    have hdvd_lhs : m * k ∣ 2 * ((k - 1) * d + (h - 1)) := dvd_mul_of_dvd_right hdvd_span 2
    have hdvd_rhs : m * k ∣ 2 * ((k - 1) * d + (h - 1)) + k := by
      rw [hpoly]
      exact dvd_mul_left (m * k) (k - 1)
    have hdvd_k : m * k ∣ k := (Nat.dvd_add_right hdvd_lhs).mp hdvd_rhs
    have hmk_le_k : m * k ≤ k := Nat.le_of_dvd hk0 hdvd_k
    have : 6 * 6 ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- Subcase 2: `h + 1 ≤ rd ≤ 2 * h - 1`.
    obtain ⟨i₀, hi₀, hmod₀⟩ := hex_mod (h - 1) (by omega)
    have hi₀_eq : i₀ = k - 1 := by
      by_contra hne
      have hi₀_lt : i₀ < k - 1 := by omega
      have hnext : (x (i₀ + 1)).val % k < h := by
        rw [hstep_mod, hmod₀]
        have hge : k ≤ h - 1 + rd := by omega
        have hsub_lt : h - 1 + rd - k < k := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt]
        omega
      exact hno_consec_mod i₀ hi₀_lt ⟨by omega, hnext⟩
    have hrd_eq : rd = h + 1 := by
      by_contra hne
      have hrd_ge : h + 2 ≤ rd := by omega
      obtain ⟨i₁, hi₁, hmod₁⟩ := hex_mod (h - 2) (by omega)
      have hi₁_ne : i₁ ≠ k - 1 := by
        intro hEq
        have : (x i₁).val % k = (x i₀).val % k := by rw [hEq, hi₀_eq]
        omega
      have hi₁_lt : i₁ < k - 1 := by omega
      have hnext : (x (i₁ + 1)).val % k < h := by
        rw [hstep_mod, hmod₁]
        have hge : k ≤ h - 2 + rd := by omega
        have hsub_lt : h - 2 + rd - k < k := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt]
        omega
      exact hno_consec_mod i₁ hi₁_lt ⟨by omega, hnext⟩
    have hx_km1_mod : (x (k - 1)).val % k = h - 1 := hi₀_eq ▸ hmod₀
    have hkm3_add : k - 3 + 1 + 1 = k - 1 := by omega
    have htwo_rd : (x (k - 1)).val % k = ((x (k - 3)).val % k + (rd + rd)) % k := by
      have h1 := hstep_mod (k - 3)
      have h2 := hstep_mod (k - 3 + 1)
      rw [hkm3_add] at h2
      rw [h2, h1, Nat.mod_add_mod, add_assoc]
    have hx_km3_mod : (x (k - 3)).val % k = h - 3 := by
      set r3 := (x (k - 3)).val % k
      have hr3_lt : r3 < k := Nat.mod_lt _ hk0
      have hsum_eq : rd + rd = 2 + 1 * k := by omega
      rw [hx_km1_mod, hsum_eq, ← add_assoc, Nat.add_mul_mod_self_right] at htwo_rd
      by_cases hlt : r3 + 2 < k
      · have := Nat.mod_eq_of_lt hlt; omega
      · have hge : k ≤ r3 + 2 := by omega
        have hsub_lt : r3 + 2 - k < k := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at htwo_rd
        omega
    have htop_km1 := hx_top_of_mod_lt (k - 1) (by omega) (by omega)
    have htop_km3 := hx_top_of_mod_lt (k - 3) (by omega) (by omega)
    have hkm3_2 : k - 3 + 2 = k - 1 := by omega
    have hts := hTwoStep (k - 3) (by omega) htop_km3.2 (by rw [hkm3_2]; exact htop_km1.2)
    rw [hkm3_2] at hts
    omega

/-- Every $k$-term cyclic arithmetic progression $A \subseteq \mathrm{constructedFTrunc}(m, k)$ mod
$mk$ ($3 \le k \le m$) contains both an element of `altPartFirst (constructedFTrunc m k) k` and an
element of `altPartSecond (constructedFTrunc m k) k`. -/
theorem exists_mem_altParts_of_subset_constructedFTrunc {m k : ℕ} {A : Finset (ZMod (m * k))}
    (hk : 3 ≤ k) (hkm : k ≤ m) (hA : IsCyclicArithProg (m * k) k A)
    (hsub : A ⊆ constructedFTrunc m k) :
    (∃ x ∈ A, x ∈ altPartFirst (constructedFTrunc m k) k) ∧
    (∃ y ∈ A, y ∈ altPartSecond (constructedFTrunc m k) k) := by
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  have hmk_pos : 0 < m * k := Nat.mul_pos hm0 hk0
  have : NeZero (m * k) := ⟨hmk_pos.ne'⟩
  -- Normalize the progression so that `1 ≤ d` and `2 * d ≤ m * k`.
  have hex_norm : ∃ d : ℕ, ∃ a : ZMod (m * k),
      1 ≤ d ∧ 2 * d ≤ m * k ∧
      IsCyclicArithProgWithDiff (m * k) k A d ∧
      A = cyclicArithProgSet (m * k) k a d := by
    rcases isCyclicArithProg_iff.mp hA with ⟨d₀, hd₀⟩
    rcases isCyclicArithProgWithDiff_iff.mp hd₀ with ⟨hd₀_pos, hd₀_lt, hcard, a₀, rfl⟩
    by_cases hle : 2 * d₀ ≤ m * k
    · exact ⟨d₀, a₀, hd₀_pos, hle, hd₀, rfl⟩
    · refine ⟨m * k - d₀, a₀ + (k - 1) • (d₀ : ZMod (m * k)), by omega, by omega, ?_,
        (cyclicArithProgSet_sub_diff (by omega) (by omega) a₀).symm⟩
      rw [isCyclicArithProgWithDiff_iff]
      refine ⟨by omega, by omega, hcard, a₀ + (k - 1) • (d₀ : ZMod (m * k)),
        (cyclicArithProgSet_sub_diff (by omega) (by omega) a₀).symm⟩
  obtain ⟨d, a, hd1, hd_half, hdA, hA_eq⟩ := hex_norm
  set g := Nat.gcd d k
  have hg_D : g ∈ commonDiffGcdSet (m * k) k :=
    mem_commonDiffGcdSet_iff.mpr ⟨d, ⟨A, hdA⟩, rfl⟩
  rcases (mem_commonDiffGcdSet_mul_iff hm0 hk).mp hg_D with ⟨hg1, _, hgdvd⟩
  have hgk : g ≤ k := Nat.le_of_dvd hk0 hgdvd
  -- Case 1: `g = k` (i.e. `k ∣ d`).
  by_cases hgk_eq : g = k
  · have hdvd_d : k ∣ d := hgk_eq ▸ Nat.gcd_dvd_left d k
    exact exists_mem_altParts_of_dvd_of_subset_constructedFTrunc hk hkm hdA hsub hdvd_d
  -- Case 2: `1 < g < k` is impossible.
  by_cases hg_gt1 : 1 < g
  · exfalso
    have h2g : 2 * g ≤ k := by
      obtain ⟨q, hq⟩ := hgdvd
      have hq2 : 2 ≤ q := by
        by_contra hlt2
        have : q = 0 ∨ q = 1 := by omega
        rcases this with rfl | rfl <;> omega
      calc 2 * g = g * 2 := mul_comm 2 g
        _ ≤ g * q := Nat.mul_le_mul_left g hq2
        _ = k := hq.symm
    obtain ⟨r₀, hr₀_lt, hcard_r₀, _⟩ :=
      le_card_filter_val_mod_eq_of_isCyclicArithProgWithDiff hm0 hk hdA (r := 0) hk0
    have hle1 := card_filter_mod_eq_le_one_of_subset_constructedFTrunc hk hkm hsub
      (r := r₀) (by omega)
    omega
  -- Case 3: `g = 1` (i.e. `Nat.Coprime d k`).
  have hg_eq1 : g = 1 := by omega
  have hcop : Nat.Coprime d k := hg_eq1
  set h := k / 2
  have hh1 : 1 ≤ h := by omega
  set R₀ := ∑ s ∈ Finset.Icc 1 (k - 1), blockMaxDivisor k k s
  -- Helper: any two elements of `A` whose ranks in `constructedFTrunc m k` have quotients by `h`
  -- differing by `1` yield one element in `altPartFirst` and one in `altPartSecond`.
  have hfinish_of_quot_succ : ∀ u ∈ A, ∀ v ∈ A,
      rankInFinset (constructedFTrunc m k) v / h =
        rankInFinset (constructedFTrunc m k) u / h + 1 →
      (∃ x ∈ A, x ∈ altPartFirst (constructedFTrunc m k) k) ∧
      (∃ y ∈ A, y ∈ altPartSecond (constructedFTrunc m k) k) := by
    intro u hu v hv hq
    have huF : u ∈ constructedFTrunc m k := hsub hu
    have hvF : v ∈ constructedFTrunc m k := hsub hv
    rcases Nat.mod_two_eq_zero_or_one (rankInFinset (constructedFTrunc m k) u / h) with h0 | h1
    · refine ⟨⟨u, hu, ?_⟩, ⟨v, hv, ?_⟩⟩
      · rw [altPartFirst_def, Finset.mem_filter]
        exact ⟨huF, h0⟩
      · rw [altPartSecond_def, Finset.mem_filter]
        refine ⟨hvF, ?_⟩
        change (rankInFinset (constructedFTrunc m k) v / h) % 2 = 1
        rw [hq]
        omega
    · refine ⟨⟨v, hv, ?_⟩, ⟨u, hu, ?_⟩⟩
      · rw [altPartFirst_def, Finset.mem_filter]
        refine ⟨hvF, ?_⟩
        change (rankInFinset (constructedFTrunc m k) v / h) % 2 = 0
        rw [hq]
        omega
      · rw [altPartSecond_def, Finset.mem_filter]
        exact ⟨huF, h1⟩
  -- Helper: for any `r < k - h`, `((k * (k - 1) + r : ℕ) : ZMod (m * k)) ∈ A`.
  have htop_mem_A : ∀ r < k - h, ((k * (k - 1) + r : ℕ) : ZMod (m * k)) ∈ A := by
    intro r hr
    obtain ⟨_, _, _, h1⟩ :=
      le_card_filter_val_mod_eq_of_isCyclicArithProgWithDiff hm0 hk hdA (r := r) (by omega)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (h1 hg_eq1))
    rcases Finset.mem_filter.mp hx with ⟨hxA, hxr⟩
    have hx_val := (div_eq_sub_one_of_mem_constructedFTrunc_of_mod_lt hk hkm (hsub hxA)
      (by omega)).2.1
    have hEq : ((k * (k - 1) + r : ℕ) : ZMod (m * k)) = x := by
      rw [← hxr, ← hx_val, ZMod.natCast_zmod_val]
    rwa [hEq]
  -- Subcase 3a: `R₀ / h ≠ (R₀ + (k - h - 1)) / h` (covers all odd `k` and `k = 4`).
  by_cases hquot_ne : R₀ / h ≠ (R₀ + (k - h - 1)) / h
  · let u : ZMod (m * k) := ((k * (k - 1) + 0 : ℕ) : ZMod (m * k))
    let v : ZMod (m * k) := ((k * (k - 1) + (k - h - 1) : ℕ) : ZMod (m * k))
    have huA : u ∈ A := htop_mem_A 0 (by omega)
    have hvA : v ∈ A := htop_mem_A (k - h - 1) (by omega)
    have hu_rk : rankInFinset (constructedFTrunc m k) u = R₀ + 0 :=
      (mem_and_rankInFinset_constructedFTrunc_top hk hkm (r := 0) hk0).2
    have hv_rk : rankInFinset (constructedFTrunc m k) v = R₀ + (k - h - 1) :=
      (mem_and_rankInFinset_constructedFTrunc_top hk hkm (r := k - h - 1) (by omega)).2
    have hq_succ : (R₀ + (k - h - 1)) / h = R₀ / h + 1 := by
      have hdiv_mod : h * (R₀ / h) + R₀ % h = R₀ := Nat.div_add_mod R₀ h
      have hmod_lt : R₀ % h < h := Nat.mod_lt R₀ hh1
      have hle_h : k - h - 1 ≤ h := by omega
      have hlo : R₀ / h ≤ (R₀ + (k - h - 1)) / h :=
        Nat.div_le_div_right (Nat.le_add_right R₀ _)
      have hhi : (R₀ + (k - h - 1)) / h < R₀ / h + 2 := by
        rw [Nat.div_lt_iff_lt_mul hh1]
        have : (R₀ / h + 2) * h = h * (R₀ / h) + 2 * h := by ring
        omega
      omega
    apply hfinish_of_quot_succ u huA v hvA
    rw [hu_rk, hv_rk, add_zero, hq_succ]
  -- Subcase 3b: `R₀ / h = (R₀ + (k - h - 1)) / h`, which forces `k = 2 * h` with `h ≥ 3`,
  -- hence `d = 1`.
  push Not at hquot_ne
  have hk_even : k = 2 * h := by
    by_contra hne
    have hkh : k - h - 1 = h := by omega
    rw [hkh, Nat.add_div_right _ hh1] at hquot_ne
    omega
  have hR₀_mod : R₀ % h = 0 := by
    by_contra hne
    have hdiv_mod : h * (R₀ / h) + R₀ % h = R₀ := Nat.div_add_mod R₀ h
    have hmod_lt : R₀ % h < h := Nat.mod_lt R₀ hh1
    have hge : h * (R₀ / h + 1) ≤ R₀ + (k - h - 1) := by
      have : h * (R₀ / h + 1) = h * (R₀ / h) + h := by ring
      omega
    have hle_div : R₀ / h + 1 ≤ (R₀ + (k - h - 1)) / h :=
      (Nat.le_div_iff_mul_le hh1).mpr (by rw [mul_comm]; exact hge)
    omega
  have hh3 : 3 ≤ h := by
    by_contra hlt3
    have hh2 : h = 2 := by omega
    have hk4 : k = 4 := by omega
    have hR₀_4 : R₀ = 5 := by
      dsimp [R₀]
      rw [hk4]
      have hIcc : (Finset.Icc 1 (4 - 1) : Finset ℕ) = {1, 2, 3} := by decide
      rw [hIcc]
      have hb1 : blockMaxDivisor 4 4 1 = 1 := by
        obtain ⟨_, h1, h2, _, _⟩ :=
          blockMaxDivisor_mem_and_le (m := 4) (k := 4) (t := 1) (by decide) (by decide) le_rfl
        omega
      have hb2 : blockMaxDivisor 4 4 2 = 2 := by
        have hmem2 : 2 ∈ commonDiffGcdSet (4 * 4) 4 :=
          (mem_commonDiffGcdSet_mul_iff (m := 4) (k := 4) (by decide) (by decide)).mpr
            ⟨by decide, by decide, by decide⟩
        have hle :=
          (blockMaxDivisor_mem_and_le (m := 4) (k := 4) (t := 2) (by decide) (by decide)
            (by decide)).2.2.1
        have hge := le_blockMaxDivisor hmem2 le_rfl
        omega
      have hb3 : blockMaxDivisor 4 4 3 = 2 := by
        have hmem2 : 2 ∈ commonDiffGcdSet (4 * 4) 4 :=
          (mem_commonDiffGcdSet_mul_iff (m := 4) (k := 4) (by decide) (by decide)).mpr
            ⟨by decide, by decide, by decide⟩
        obtain ⟨_, _, hle3, _, hdvd4⟩ :=
          blockMaxDivisor_mem_and_le (m := 4) (k := 4) (t := 3) (by decide) (by decide)
            (by decide)
        have hge2 := le_blockMaxDivisor hmem2 (by decide : 2 ≤ 3)
        have hne3 : blockMaxDivisor 4 4 3 ≠ 3 := by
          intro h3
          rw [h3] at hdvd4
          exact absurd hdvd4 (by decide)
        omega
      simp [hb1, hb2, hb3]
    rw [hR₀_4, hh2] at hR₀_mod
    exact absurd hR₀_mod (by decide)
  have hsub_prog : cyclicArithProgSet (m * k) k a d ⊆ constructedFTrunc m k := hA_eq ▸ hsub
  have hd_eq1 : d = 1 :=
    eq_one_of_subset_constructedFTrunc_of_even hh3 hk_even hkm hd1 hd_half hcop hsub_prog
  -- With `d = 1`, `x i = a + i` has `(x i).val = a.val + i` for all `i < k`, so `x 0` and `x h`
  -- differ in rank by `h`.
  let x : ℕ → ZMod (m * k) := fun i ↦ a + i • ((1 : ℕ) : ZMod (m * k))
  have hx_mem_A : ∀ i < k, x i ∈ A := by
    intro i hi
    rw [hA_eq, hd_eq1]
    exact mem_cyclicArithProgSet_iff.mpr ⟨⟨i, hi⟩, rfl⟩
  have hx_val : ∀ i < k, (x i).val = a.val + i := by
    intro i
    induction i with
    | zero => intro _; simp [x]
    | succ i ih =>
      intro hi
      have hsucc : x (i + 1) = x i + ((1 : ℕ) : ZMod (m * k)) := by
        dsimp [x]; rw [succ_nsmul, add_assoc]
      have hxi_val := ih (by omega)
      have hxi_hi : (x i).val < k * k :=
        (mem_constructedFTrunc_iff.mp (hsub (hx_mem_A i (by omega)))).2
      have hlt_mk : (x i).val + 1 < m * k := by
        have hxi1_lo : k - 1 ≤ (x (i + 1)).val :=
          val_ge_sub_one_of_mem_constructedF hm0 hk
            (mem_constructedFTrunc_iff.mp (hsub (hx_mem_A (i + 1) hi))).1
        rcases val_add_natCast_choice (by omega : 1 < m * k) (x i) with ⟨hlt, _⟩ | ⟨_, hWrap⟩
        · exact hlt
        · rw [← hsucc] at hWrap
          have hkk : k * k ≤ m * k := Nat.mul_le_mul_right k hkm
          omega
      rcases val_add_natCast_choice (by omega : 1 < m * k) (x i) with ⟨_, hEq⟩ | ⟨hge, _⟩
      · rw [hsucc, hEq, hxi_val, add_assoc]
      · omega
  have hrk_xh :
      rankInFinset (constructedFTrunc m k) (x h) =
        rankInFinset (constructedFTrunc m k) (x 0) + h := by
    have h0 : (x 0).val = a.val := by rw [hx_val 0 hk0, add_zero]
    have hh_val : (x h).val = a.val + h := hx_val h (by omega)
    let S₁ := (constructedFTrunc m k).filter (fun z ↦ z.val < (x 0).val)
    let S₂ := (constructedFTrunc m k).filter (fun z ↦ (x 0).val ≤ z.val ∧ z.val < (x h).val)
    have hunion :
        (constructedFTrunc m k).filter (fun z ↦ z.val < (x h).val) = S₁ ∪ S₂ := by
      ext z
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      rw [h0, hh_val, ← and_or_left]
      exact and_congr_right fun _ ↦ by omega
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [S₁, S₂, Finset.mem_filter] at hz₁ hz₂
      omega
    have hS₂_eq : S₂ = (Finset.range h).image x := by
      ext z
      simp only [S₂, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      rw [h0, hh_val]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, hlo, hhi⟩
        set i := z.val - a.val
        have hi_lt : i < h := by omega
        refine ⟨i, hi_lt, ?_⟩
        apply ZMod.val_injective
        rw [hx_val i (by omega)]
        omega
      · rintro ⟨i, hi_lt, rfl⟩
        have hval_i := hx_val i (by omega)
        exact ⟨hsub (hx_mem_A i (by omega)), by omega, by omega⟩
    have hinj_x : Set.InjOn x (Finset.range h : Set ℕ) := by
      intro i₁ hi₁ i₂ hi₂ hEq
      rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
      have hval := congrArg ZMod.val hEq
      rw [hx_val i₁ (by omega), hx_val i₂ (by omega)] at hval
      omega
    rw [rankInFinset_def, hunion, Finset.card_union_of_disjoint hdisj, ← rankInFinset_def,
      hS₂_eq, Finset.card_image_of_injOn hinj_x, Finset.card_range]
  apply hfinish_of_quot_succ (x 0) (hx_mem_A 0 hk0) (x h) (hx_mem_A h (by omega))
  rw [hrk_xh, Nat.add_div_right _ hh1]

/-- For $3 \le k \le m$, `altPartFirst (constructedFTrunc m k) k` ($F^{k'}$) contains no $k$-term
cyclic arithmetic progressions mod $mk$. -/
theorem isAPFree_altPartFirst_constructedFTrunc {m k : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m) :
    IsAPFree (m * k) k (altPartFirst (constructedFTrunc m k) k) := by
  rw [isAPFree_iff]
  intro A hA hsub
  have hsub_F : A ⊆ constructedFTrunc m k := by
    rw [altPartFirst_def] at hsub
    exact hsub.trans (Finset.filter_subset _ _)
  obtain ⟨_, ⟨y, hyA, hy2⟩⟩ := exists_mem_altParts_of_subset_constructedFTrunc hk hkm hA hsub_F
  exact Finset.disjoint_left.mp (altPartFirst_union_altPartSecond (constructedFTrunc m k) k).2
    (hsub hyA) hy2

/-- For $3 \le k \le m$, `altPartSecond (constructedFTrunc m k) k` ($F^{k''}$) contains no $k$-term
cyclic arithmetic progressions mod $mk$. -/
theorem isAPFree_altPartSecond_constructedFTrunc {m k : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m) :
    IsAPFree (m * k) k (altPartSecond (constructedFTrunc m k) k) := by
  rw [isAPFree_iff]
  intro A hA hsub
  have hsub_F : A ⊆ constructedFTrunc m k := by
    rw [altPartSecond_def] at hsub
    exact hsub.trans (Finset.filter_subset _ _)
  obtain ⟨⟨x, hxA, hx1⟩, _⟩ := exists_mem_altParts_of_subset_constructedFTrunc hk hkm hA hsub_F
  exact Finset.disjoint_left.mp (altPartFirst_union_altPartSecond (constructedFTrunc m k) k).2
    hx1 (hsub hxA)

/-- For $k \ge 3$, $F' = \mathrm{altPartFirst}(\mathrm{constructedF}(k, k), k)$ contains no $k$-term
cyclic arithmetic progressions mod $k^2$. -/
theorem isAPFree_altPartFirst_constructedF_sq {k : ℕ} (hk : 3 ≤ k) :
    IsAPFree (k * k) k (altPartFirst (constructedF k k) k) := by
  simpa [constructedFTrunc_self (by omega : 0 < k)] using
    isAPFree_altPartFirst_constructedFTrunc hk le_rfl

/-- For $k \ge 3$, $F'' = \mathrm{altPartSecond}(\mathrm{constructedF}(k, k), k)$ contains no
$k$-term cyclic arithmetic progressions mod $k^2$. -/
theorem isAPFree_altPartSecond_constructedF_sq {k : ℕ} (hk : 3 ≤ k) :
    IsAPFree (k * k) k (altPartSecond (constructedF k k) k) := by
  simpa [constructedFTrunc_self (by omega : 0 < k)] using
    isAPFree_altPartSecond_constructedFTrunc hk le_rfl

/-- **Chromatic bounds for $m = k$ (`\label{prop:4.2new}`, Proposition 4.3)**: let $k \ge 3$. Then
$2 \le \chi(k^2, k) \le 3$. -/
theorem cyclicChromaticNum_sq_bounds {k : ℕ} [NeZero (k * k)] (hk : 3 ≤ k) :
    2 ≤ cyclicChromaticNum (k * k) k ∧ cyclicChromaticNum (k * k) k ≤ 3 := by
  refine ⟨two_le_cyclicChromaticNum hk (Nat.le_mul_of_pos_left k (by omega)), ?_⟩
  let P : Fin 3 → Finset (ZMod (k * k)) := fun i ↦
    if i.1 = 0 then constructedB k k
    else if i.1 = 1 then altPartFirst (constructedF k k) k
    else altPartSecond (constructedF k k) k
  apply cyclicChromaticNum_le_of_isAPFree_cover hk (by decide) P
  · intro x
    by_cases hxF : x ∈ constructedF k k
    · have hunion := (altPartFirst_union_altPartSecond (constructedF k k) k).1
      rw [← hunion, Finset.mem_union] at hxF
      rcases hxF with hx1 | hx2
      · exact ⟨⟨1, by decide⟩, by simp [P, hx1]⟩
      · exact ⟨⟨2, by decide⟩, by simp [P, hx2]⟩
    · refine ⟨⟨0, by decide⟩, ?_⟩
      simp [P, constructedB_def, hxF]
  · intro i
    fin_cases i
    · simpa [P] using isAPFree_constructedB (by omega : 0 < k) hk
    · simpa [P] using isAPFree_altPartFirst_constructedF_sq hk
    · simpa [P] using isAPFree_altPartSecond_constructedF_sq hk

end Papers.arxiv_2509_07926

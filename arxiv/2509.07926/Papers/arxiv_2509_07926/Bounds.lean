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

public import Papers.arxiv_2509_07926.CommonDiff

/-!
# Bounds for $b(mk, k)$ and Construction of AP-Free Subsets

Formalizes Section 3 (`\label{sec:3}`: Bounds for $b(mk, k)$), Theorem 1.3,
the second half of Proposition 2.4, Corollary 2.6, Proposition 1.2, and
Proposition 3.7 of Benjamin Liber, *On the Independence Numbers of the Cyclic Van der Waerden
Hypergraphs* (`arXiv:2509.07926v2`).

## Main declarations

- `Papers.arxiv_2509_07926.val_mod_eq_of_isCyclicArithProgWithDiff_of_dvd`,
  `Papers.arxiv_2509_07926.exists_unique_residue_of_isCyclicArithProgWithDiff_of_dvd`:
  all elements of a cyclic arithmetic progression mod $N$ with common difference $d \mid N$ lie in a
  single congruence class mod $d$.
- `Papers.arxiv_2509_07926.residueTargetSet`,
  `Papers.arxiv_2509_07926.consecutiveResidueSubset`,
  `Papers.arxiv_2509_07926.exists_consecutiveResidueSubset_of_isCyclicArithProgWithDiff`:
  every $k$-term cyclic arithmetic progression mod $mk$ with common difference $d \in D(mk, k)$ and
  residue $\beta \bmod d$ contains $d$ consecutive elements of
  $S = \{k - \alpha, 2k - \alpha, \ldots, mk - \alpha\}$ ($\alpha = d - \beta$).
- `Papers.arxiv_2509_07926.cyclicIntervalSet`, `Papers.arxiv_2509_07926.tailIntervalSet`,
  `Papers.arxiv_2509_07926.cyclicIntervalSet_inter_tailIntervalSet_nonempty`:
  every cyclic interval of length $d$ in $\mathbb{Z}_N$ intersects $\{d - 1, \ldots, N - 1\}$.
- `Papers.arxiv_2509_07926.constructedFRow`, `Papers.arxiv_2509_07926.constructedFSlice`,
  `Papers.arxiv_2509_07926.prevCommonDiffGcd`, `Papers.arxiv_2509_07926.constructedFComponent`,
  `Papers.arxiv_2509_07926.constructedF`, `Papers.arxiv_2509_07926.constructedB`:
  Construction 3.4 of $F_i$, $F = \bigcup_{i=0}^j F_i$, and $B = \mathbb{Z}_{mk} \setminus F$.
- `Papers.arxiv_2509_07926.disjoint_constructedFSlice`,
  `Papers.arxiv_2509_07926.disjoint_constructedFComponent`: pairwise disjointness of the sets
  $F_i$.
- `Papers.arxiv_2509_07926.card_constructedF`,
  `Papers.arxiv_2509_07926.card_constructedF_of_sorted`:
  $|F| = \sum_{i=0}^j (d_i - d_{i-1})(m - d_i + 1)$.
- `Papers.arxiv_2509_07926.isAPFree_constructedB`,
  `Papers.arxiv_2509_07926.main_theorem_maxAPFreeSize_bounds`,
  `Papers.arxiv_2509_07926.main_theorem_maxAPFreeSize_bounds_of_sorted`:
  $mk - m \ge b(mk, k) \ge mk - \sum_{i=0}^j (d_i - d_{i-1})(m - d_i + 1)$.
- `Papers.arxiv_2509_07926.maxAPFreeSize_mul_eq_of_commonDiffGcdSet_eq_singleton`,
  `Papers.arxiv_2509_07926.maxAPFreeSize_mul_eq_iff_forall_dvd_gt`,
  `Papers.arxiv_2509_07926.maxAPFreeSize_two_mul_of_commonDiffGcdSet_eq_singleton`,
  `Papers.arxiv_2509_07926.maxAPFreeSize_two_mul_of_commonDiffGcdSet_eq_pair`,
  `Papers.arxiv_2509_07926.maxAPFreeSize_sq_bounds_of_prime`: consequences and special cases.

## Source correspondence

- `\label{lem:3.1real}` (lines 248–255): `val_mod_eq_of_isCyclicArithProgWithDiff_of_dvd`,
  `exists_unique_residue_of_isCyclicArithProgWithDiff_of_dvd`.
- `\label{lem:cons}` (lines 257–293): `residueTargetSet`, `mem_residueTargetSet_iff_val_add_dvd`,
  `consecutiveResidueSubset`, `exists_consecutiveResidueSubset_of_isCyclicArithProgWithDiff`.
- `\label{lem:nonemptycon}` (lines 295–302): `cyclicIntervalSet`, `tailIntervalSet`,
  `cyclicIntervalSet_inter_tailIntervalSet_nonempty`.
- `\label{cons:3.3}` & Examples (lines 308–331): `constructedFComponent`, `constructedF`,
  `constructedB`, `example_constructedF_three_fifteen`, `example_constructedF_ten_nine`.
- `\label{lem:disjointf}` (lines 333–352): `disjoint_constructedFSlice`,
  `disjoint_constructedFComponent`.
- `\label{prop:sizeoff}` (lines 356–369): `card_constructedF`, `card_constructedF_of_sorted`.
- `\label{maintheorem}` & Section 3.3–3.4 Examples (lines 144–149, 371–407):
  `isAPFree_constructedB`, `main_theorem_maxAPFreeSize_bounds`,
  `main_theorem_maxAPFreeSize_bounds_of_sorted`, `example_bounds_three_four`,
  `example_bounds_nine_nine`.
- `\label{prop:1.1}` (second part, lines 125–127, 210–213, 411–419), Corollary 2.6 (lines 233–239),
  Proposition 1.2 & Remark (lines 129–138), Proposition 3.7 (lines 425–439):
  `maxAPFreeSize_mul_eq_of_commonDiffGcdSet_eq_singleton`,
  `maxAPFreeSize_mul_eq_iff_forall_dvd_gt`,
  `commonDiffGcdSet_two_mul_eq_singleton_iff_odd`,
  `commonDiffGcdSet_two_mul_eq_pair_iff_even`,
  `maxAPFreeSize_two_mul_of_commonDiffGcdSet_eq_singleton`,
  `maxAPFreeSize_two_mul_of_commonDiffGcdSet_eq_pair`,
  `maxAPFreeSize_sq_bounds_of_prime`.

## Formalization Notes

None in this module.
-/

public section

open scoped Finset

namespace Papers.arxiv_2509_07926

/-! ### 1. Section 3.1: Important Lemmas -/

/-- For $1 \le t \le m$ and $1 \le \alpha \le k$, the element
`((t * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k))` has representative value `t * k - α`, quotient
`(· / k) = t - 1`, and remainder `(· % k) = k - α`. -/
theorem val_mul_sub_natCast {m k t α : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m) (hα1 : 1 ≤ α)
    (hαk : α ≤ k) :
    (((t * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k))).val = t * k - α ∧
    (((t * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k))).val / k = t - 1 ∧
    (((t * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k))).val % k = k - α := by
  have hm0 : 0 < m := by omega
  have hk0 : 0 < k := by omega
  have : NeZero (m * k) := ⟨(Nat.mul_pos hm0 hk0).ne'⟩
  have hle : α ≤ t * k := hαk.trans (Nat.le_mul_of_pos_left k ht1)
  have hlt : t * k - α < m * k := by
    have htk : t * k ≤ m * k := Nat.mul_le_mul_right k htm
    omega
  have hcast :
      ((t * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k)) =
        ((t * k - α : ℕ) : ZMod (m * k)) := (Nat.cast_sub hle).symm
  have hval : (((t * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k))).val = t * k - α := by
    rw [hcast, ZMod.val_natCast_of_lt hlt]
  have hdecomp : t * k - α = (k - α) + (t - 1) * k := by
    have h1 : (t - 1) * k + k = t * k := by
      calc (t - 1) * k + k = (t - 1 + 1) * k := by ring
        _ = t * k := by rw [Nat.sub_add_cancel ht1]
    omega
  have hrem_lt : k - α < k := by omega
  refine ⟨hval, ?_, ?_⟩
  · rw [hval, hdecomp, Nat.add_mul_div_right _ _ hk0, Nat.div_eq_of_lt hrem_lt, zero_add]
  · rw [hval, hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]

/-- Two elements `t₁ * k - α₁` and `t₂ * k - α₂` in `ZMod (m * k)` ($1 \le t_i \le m$,
$1 \le \alpha_i \le k$) are equal if and only if $t_1 = t_2$ and $\alpha_1 = \alpha_2$. -/
theorem mul_sub_natCast_inj {m k t₁ α₁ t₂ α₂ : ℕ} (ht₁ : 1 ≤ t₁) (htm₁ : t₁ ≤ m)
    (hα₁ : 1 ≤ α₁) (hαk₁ : α₁ ≤ k) (ht₂ : 1 ≤ t₂) (htm₂ : t₂ ≤ m) (hα₂ : 1 ≤ α₂)
    (hαk₂ : α₂ ≤ k) :
    (((t₁ * k : ℕ) : ZMod (m * k)) - (α₁ : ZMod (m * k)) =
      ((t₂ * k : ℕ) : ZMod (m * k)) - (α₂ : ZMod (m * k))) ↔ t₁ = t₂ ∧ α₁ = α₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  have h1 := val_mul_sub_natCast ht₁ htm₁ hα₁ hαk₁
  have h2 := val_mul_sub_natCast ht₂ htm₂ hα₂ hαk₂
  have hdiv : t₁ - 1 = t₂ - 1 := by rw [← h1.2.1, ← h2.2.1, h]
  have hmod : k - α₁ = k - α₂ := by rw [← h1.2.2, ← h2.2.2, h]
  omega

/-- If $g \mid N$ ($N > 0$) and $g \mid d$, then every element of `cyclicArithProgSet N k t d` has
the same remainder modulo $g$ as the base $t$. -/
theorem val_mod_eq_of_mem_cyclicArithProgSet_of_dvd {N k d g : ℕ} [NeZero N] {t x : ZMod N}
    (hgN : g ∣ N) (hgd : g ∣ d) (hx : x ∈ cyclicArithProgSet N k t d) :
    x.val % g = t.val % g := by
  rcases mem_cyclicArithProgSet_iff.mp hx with ⟨i, rfl⟩
  have hcast :
      t + (i.1 : ℕ) • (d : ZMod N) = ((t.val + i.1 * d : ℕ) : ZMod N) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val t, nsmul_eq_mul]
    push_cast
    rfl
  rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hgN]
  obtain ⟨q, rfl⟩ := hgd
  have hmul : t.val + i.1 * (g * q) = t.val + (i.1 * q) * g := by ring
  rw [hmul, Nat.add_mul_mod_self_right]

/-- **Congruence-class invariance**: if $d, N \in \mathbb{Z}^+$ with
$d \mid N$ and $A$ is a cyclic arithmetic progression mod $N$ with common difference $d$, then all
elements of $A$ lie in the same congruence class modulo $d$. -/
theorem val_mod_eq_of_isCyclicArithProgWithDiff_of_dvd {N k d : ℕ} {A : Finset (ZMod N)}
    (hdN : d ∣ N) (hA : IsCyclicArithProgWithDiff N k A d)
    {x y : ZMod N} (hx : x ∈ A) (hy : y ∈ A) :
    x.val % d = y.val % d := by
  rcases isCyclicArithProgWithDiff_iff.mp hA with ⟨hd0, hdlt, _, t, rfl⟩
  have : NeZero N := ⟨by omega⟩
  rw [val_mod_eq_of_mem_cyclicArithProgSet_of_dvd hdN dvd_rfl hx,
    val_mod_eq_of_mem_cyclicArithProgSet_of_dvd hdN dvd_rfl hy]

/-- When $d, N \in \mathbb{Z}^+$, $d \mid N$, $k \ge 1$, and $A$ is a $k$-term cyclic arithmetic
progression mod $N$ with common difference $d$, there exists a unique $\beta \in \{0, \ldots, d-1\}$
such that $x.\mathrm{val} \equiv \beta \pmod d$ for all $x \in A$. -/
theorem exists_unique_residue_of_isCyclicArithProgWithDiff_of_dvd {N k d : ℕ}
    {A : Finset (ZMod N)} (hk : 1 ≤ k) (hdN : d ∣ N)
    (hA : IsCyclicArithProgWithDiff N k A d) :
    ∃! β : ℕ, β < d ∧ ∀ x ∈ A, x.val % d = β := by
  rcases isCyclicArithProgWithDiff_iff.mp hA with ⟨hd0, hdlt, hcard, t, rfl⟩
  have : NeZero N := ⟨by omega⟩
  refine ⟨t.val % d, ⟨Nat.mod_lt t.val hd0, fun x hx ↦
    val_mod_eq_of_mem_cyclicArithProgSet_of_dvd hdN dvd_rfl hx⟩, ?_⟩
  rintro β ⟨_, hβ⟩
  have hmem : t ∈ cyclicArithProgSet N k t d := by
    rw [mem_cyclicArithProgSet_iff]
    exact ⟨⟨0, hk⟩, by simp⟩
  exact (hβ t hmem).symm

/-- The target residue set $S = \{k - \alpha, 2k - \alpha, \ldots, mk - \alpha\} \subseteq
\mathbb{Z}_{mk}$ of Lemma 3.2. -/
def residueTargetSet (m k α : ℕ) : Finset (ZMod (m * k)) :=
  (Finset.Icc 1 m).image (fun j ↦ ((j * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k)))

theorem residueTargetSet_def (m k α : ℕ) :
    residueTargetSet m k α =
      (Finset.Icc 1 m).image (fun j ↦ ((j * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k))) := by rfl

@[simp]
theorem mem_residueTargetSet_iff {m k α : ℕ} {x : ZMod (m * k)} :
    x ∈ residueTargetSet m k α ↔
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ ((j * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k)) = x := by
  simp [residueTargetSet_def, and_assoc]

/-- For $m > 0$ and $1 \le \alpha \le k$, an element $x \in \mathbb{Z}_{mk}$ belongs to
$S = \{k - \alpha, 2k - \alpha, \ldots, mk - \alpha\}$ if and only if
$x \equiv -\alpha \pmod k$ (i.e. $k \mid (x.\mathrm{val} + \alpha)$). -/
theorem mem_residueTargetSet_iff_val_add_dvd {m k α : ℕ} (hm : 0 < m) (hα1 : 1 ≤ α)
    (hαk : α ≤ k) (x : ZMod (m * k)) :
    x ∈ residueTargetSet m k α ↔ k ∣ x.val + α := by
  have hk0 : 0 < k := by omega
  have : NeZero (m * k) := ⟨(Nat.mul_pos hm hk0).ne'⟩
  rw [mem_residueTargetSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj1, hjm, rfl⟩
    have hval := (val_mul_sub_natCast hj1 hjm hα1 hαk).1
    rw [hval, Nat.sub_add_cancel (hαk.trans (Nat.le_mul_of_pos_left k hj1))]
    exact dvd_mul_left k j
  · rintro ⟨j, hj⟩
    rw [mul_comm k j] at hj
    have hj1 : 1 ≤ j := by
      by_contra h0
      have : j = 0 := by omega
      rw [this, zero_mul] at hj
      omega
    have hjm : j ≤ m := by
      have hlt : j * k < (m + 1) * k := by
        calc j * k = x.val + α := hj.symm
          _ < m * k + k := Nat.add_lt_add_of_lt_of_le x.val_lt hαk
          _ = (m + 1) * k := by ring
      have : j < m + 1 := Nat.lt_of_mul_lt_mul_right hlt
      omega
    refine ⟨j, hj1, hjm, ?_⟩
    have hval := (val_mul_sub_natCast hj1 hjm hα1 hαk).1
    apply ZMod.val_injective
    rw [hval, ← hj, Nat.add_sub_cancel]

/-- The $d$-element cyclic consecutive subset
$\{j k - \alpha, (j + 1)k - \alpha, \ldots, (j + d - 1)k - \alpha\} \pmod{mk}$ of
`residueTargetSet m k α`. -/
def consecutiveResidueSubset (m k α d j : ℕ) : Finset (ZMod (m * k)) :=
  (Finset.range d).image (fun u ↦ (((j + u) * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k)))

theorem consecutiveResidueSubset_def (m k α d j : ℕ) :
    consecutiveResidueSubset m k α d j =
      (Finset.range d).image
        (fun u ↦ (((j + u) * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k))) := by rfl

/-- **Consecutive intersection lemma**: fix $d \in D(mk, k)$, let $A$ be a
$k$-term cyclic arithmetic progression mod $mk$ with common difference $d$, let
$\beta \in \{0, \ldots, d - 1\}$ satisfy $A \subseteq [\beta]_d$, and set $\alpha := d - \beta$.
Then there exists $j \in \{1, \ldots, m\}$ such that
$\{j k - \alpha, (j + 1)k - \alpha, \ldots, (j + d - 1)k - \alpha\} \pmod{mk} \subseteq A$. -/
theorem exists_consecutiveResidueSubset_of_isCyclicArithProgWithDiff {m k d β : ℕ}
    {A : Finset (ZMod (m * k))} (hm : 0 < m) (hk : 3 ≤ k)
    (hd : d ∈ commonDiffGcdSet (m * k) k) (hA : IsCyclicArithProgWithDiff (m * k) k A d)
    (hβd : β < d) (hβ : ∀ x ∈ A, x.val % d = β) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ consecutiveResidueSubset m k (d - β) d j ⊆ A := by
  have : NeZero (m * k) := ⟨(Nat.mul_pos hm (by omega)).ne'⟩
  rcases (mem_commonDiffGcdSet_mul_iff hm hk).mp hd with ⟨hd1, hdm, hddvd⟩
  rcases isCyclicArithProgWithDiff_iff.mp hA with ⟨_, _, _, a, rfl⟩
  set α := d - β
  have hα1 : 1 ≤ α := by omega
  have hαd : α ≤ d := by omega
  have hαk : α ≤ k := hαd.trans (Nat.le_of_dvd (by omega) hddvd)
  have ha_mem : a ∈ cyclicArithProgSet (m * k) k a d := by
    rw [mem_cyclicArithProgSet_iff]
    exact ⟨⟨0, by omega⟩, by simp⟩
  have ha_mod : a.val % d = β := hβ a ha_mem
  have hd_dvd_aα : d ∣ a.val + α := by
    have hlt : a.val % d < d := Nat.mod_lt a.val (by omega)
    have hdiv_mod : d * (a.val / d) + a.val % d = a.val := Nat.div_add_mod a.val d
    refine ⟨a.val / d + 1, ?_⟩
    have : d * (a.val / d + 1) = d * (a.val / d) + d := by ring
    omega
  obtain ⟨q, hq⟩ := hd_dvd_aα
  set t := k / d
  have ht_mul : d * t = k := Nat.mul_div_cancel' hddvd
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0, mul_zero] at ht_mul
      omega
    · exact hpos
  -- Solve `q + r₀ ≡ 0 (mod t)` with `r₀ < t`.
  set r₀ := (t - q % t) % t
  have hr₀_lt : r₀ < t := Nat.mod_lt _ ht0
  have ht_dvd : t ∣ q + r₀ := by
    apply Nat.dvd_of_mod_eq_zero
    have hlt : q % t < t := Nat.mod_lt q ht0
    have hdiv_mod : t * (q / t) + q % t = q := Nat.div_add_mod q t
    have hsum : q + (t - q % t) = (q / t + 1) * t := by
      have : (q / t + 1) * t = t * (q / t) + t := by ring
      omega
    dsimp [r₀]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum, Nat.mul_mod_left]
  have hk_dvd_r₀ : k ∣ a.val + α + r₀ * d := by
    have h1 : a.val + α + r₀ * d = d * (q + r₀) := by linarith
    rw [h1, ← ht_mul]
    exact mul_dvd_mul_left d ht_dvd
  have hr₀_k : r₀ < k := by
    calc r₀ < t := hr₀_lt
      _ = 1 * t := (one_mul t).symm
      _ ≤ d * t := Nat.mul_le_mul_right t hd1
      _ = k := ht_mul
  set x₀ : ZMod (m * k) := a + (r₀ : ℕ) • (d : ZMod (m * k))
  have hx₀_A : x₀ ∈ cyclicArithProgSet (m * k) k a d :=
    mem_cyclicArithProgSet_iff.mpr ⟨⟨r₀, hr₀_k⟩, rfl⟩
  have hx₀_S : x₀ ∈ residueTargetSet m k α := by
    rw [mem_residueTargetSet_iff_val_add_dvd hm hα1 hαk]
    have hcast : x₀ = ((a.val + r₀ * d : ℕ) : ZMod (m * k)) := by
      dsimp [x₀]
      conv_lhs => rw [← ZMod.natCast_zmod_val a, nsmul_eq_mul]
      push_cast
      rfl
    have hval_mod : x₀.val % k = (a.val + r₀ * d) % k := by
      rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_left k m)]
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_add_mod, hval_mod, Nat.mod_add_mod]
    have h2 : a.val + r₀ * d + α = a.val + α + r₀ * d := by omega
    rw [h2]
    exact Nat.mod_eq_zero_of_dvd hk_dvd_r₀
  obtain ⟨j, hj1, hjm, hj_eq⟩ := mem_residueTargetSet_iff.mp hx₀_S
  refine ⟨j, hj1, hjm, ?_⟩
  intro y hy
  rw [consecutiveResidueSubset_def, Finset.mem_image] at hy
  rcases hy with ⟨u, hu, rfl⟩
  rw [Finset.mem_range] at hu
  have hru_lt : r₀ + u * t < k := by
    calc r₀ + u * t < t + u * t := Nat.add_lt_add_right hr₀_lt (u * t)
      _ = (u + 1) * t := by ring
      _ ≤ d * t := Nat.mul_le_mul_right t (by omega)
      _ = k := ht_mul
  rw [mem_cyclicArithProgSet_iff]
  refine ⟨⟨r₀ + u * t, hru_lt⟩, ?_⟩
  have hstep :
      a + (r₀ + u * t : ℕ) • (d : ZMod (m * k)) =
        x₀ + ((u * k : ℕ) : ZMod (m * k)) := by
    have hmul : (r₀ + u * t) * d = r₀ * d + u * k := by
      calc (r₀ + u * t) * d = r₀ * d + u * (d * t) := by ring
        _ = r₀ * d + u * k := by rw [ht_mul]
    simp only [x₀, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
    have hcast := congrArg (Nat.cast : ℕ → ZMod (m * k)) hmul
    push_cast at hcast
    linear_combination hcast
  rw [hstep, ← hj_eq]
  push_cast
  ring

/-- General congruence intersection bound: for any $k$-term cyclic arithmetic progression $A$ mod
$mk$ with common difference $d$ and $g = \gcd(d, k)$, there exists $\alpha \in \{1, \ldots, g\}$
such that $A$ contains at least $g$ distinct elements of `residueTargetSet m k α`. -/
theorem exists_le_card_inter_residueTargetSet_of_isCyclicArithProgWithDiff {m k d : ℕ}
    {A : Finset (ZMod (m * k))} (hm : 0 < m) (hk : 3 ≤ k)
    (hA : IsCyclicArithProgWithDiff (m * k) k A d) :
    ∃ α : ℕ, 1 ≤ α ∧ α ≤ Nat.gcd d k ∧
      Nat.gcd d k ≤ #(A ∩ residueTargetSet m k α) := by
  have : NeZero (m * k) := ⟨(Nat.mul_pos hm (by omega)).ne'⟩
  rcases isCyclicArithProgWithDiff_iff.mp hA with ⟨hd0, hdN, hcard, a, rfl⟩
  set g := Nat.gcd d k
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left k hd0
  have hgk : g ∣ k := Nat.gcd_dvd_right d k
  have hgd : g ∣ d := Nat.gcd_dvd_left d k
  set β := a.val % g
  set α := g - β
  have hβg : β < g := Nat.mod_lt a.val hg1
  have hα1 : 1 ≤ α := by omega
  have hαg : α ≤ g := by omega
  have hαk : α ≤ k := hαg.trans (Nat.le_of_dvd (by omega) hgk)
  refine ⟨α, hα1, hαg, ?_⟩
  have hg_dvd_aα : g ∣ a.val + α := by
    have hdiv_mod : g * (a.val / g) + a.val % g = a.val := Nat.div_add_mod a.val g
    refine ⟨a.val / g + 1, ?_⟩
    have : g * (a.val / g + 1) = g * (a.val / g) + g := by ring
    omega
  obtain ⟨q, hq⟩ := hg_dvd_aα
  set t := k / g
  have ht_mul : g * t = k := Nat.mul_div_cancel' hgk
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0, mul_zero] at ht_mul
      omega
    · exact hpos
  set d₁ := d / g
  have hd_mul : g * d₁ = d := Nat.mul_div_cancel' hgd
  have hcop : Nat.Coprime d₁ t := by
    have h1 : Nat.gcd (g * d₁) (g * t) = g * Nat.gcd d₁ t := Nat.gcd_mul_left g d₁ t
    rw [hd_mul, ht_mul] at h1
    have h2 : g * Nat.gcd d₁ t = g * 1 := by linarith
    exact Nat.eq_of_mul_eq_mul_left hg1 h2
  -- By coprimality of `d₁` and `t`, solve `q + r₀ * d₁ ≡ 0 (mod t)` in `ZMod t`.
  have hex_r₀ : ∃ r₀ < t, t ∣ q + r₀ * d₁ := by
    have : NeZero t := ⟨ht0.ne'⟩
    let u : (ZMod t)ˣ := ZMod.unitOfCoprime d₁ hcop
    let z : ZMod t := -(q : ZMod t) * ↑u⁻¹
    refine ⟨z.val, z.val_lt, (ZMod.natCast_eq_zero_iff (q + z.val * d₁) t).mp ?_⟩
    have hu : (↑u : ZMod t) = (d₁ : ZMod t) := ZMod.coe_unitOfCoprime d₁ hcop
    push_cast
    rw [ZMod.natCast_zmod_val, ← hu]
    simp [z, mul_assoc]
  obtain ⟨r₀, hr₀_lt, ht_dvd⟩ := hex_r₀
  let idx : Fin g → Fin k := fun u ↦
    ⟨r₀ + u.1 * t, by
      calc r₀ + u.1 * t < t + u.1 * t := Nat.add_lt_add_right hr₀_lt (u.1 * t)
        _ = (u.1 + 1) * t := by ring
        _ ≤ g * t := Nat.mul_le_mul_right t u.2
        _ = k := ht_mul⟩
  have hidx_inj : Function.Injective idx := by
    intro u₁ u₂ heq
    have hval := congrArg Fin.val heq
    dsimp [idx] at hval
    have hmul : u₁.1 * t = u₂.1 * t := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right ht0 hmul)
  have hnd : ZMod.IsNondegArithProg k a (d : ZMod (m * k)) :=
    (card_cyclicArithProgSet_eq_iff (m * k) k a d).mp hcard
  let f : Fin g → ZMod (m * k) := fun u ↦ a + ((idx u).1 : ℕ) • (d : ZMod (m * k))
  have hf_inj : Function.Injective f :=
    (ZMod.isNondegArithProg_iff.mp hnd).comp hidx_inj
  have hf_mem : ∀ u : Fin g,
      f u ∈ cyclicArithProgSet (m * k) k a d ∩ residueTargetSet m k α := by
    intro u
    rw [Finset.mem_inter]
    refine ⟨mem_cyclicArithProgSet_iff.mpr ⟨idx u, rfl⟩, ?_⟩
    rw [mem_residueTargetSet_iff_val_add_dvd hm hα1 hαk]
    have hcast : f u = ((a.val + (r₀ + u.1 * t) * d : ℕ) : ZMod (m * k)) := by
      dsimp [f, idx]
      conv_lhs => rw [← ZMod.natCast_zmod_val a, nsmul_eq_mul]
      push_cast
      rfl
    have hval_mod : (f u).val % k = (a.val + (r₀ + u.1 * t) * d) % k := by
      rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_left k m)]
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_add_mod, hval_mod, Nat.mod_add_mod]
    have hdiv : k ∣ a.val + (r₀ + u.1 * t) * d + α := by
      have h1 : a.val + (r₀ + u.1 * t) * d + α =
          g * (q + r₀ * d₁) + u.1 * ((g * t) * d₁) := by
        calc a.val + (r₀ + u.1 * t) * d + α
            = (a.val + α) + r₀ * d + u.1 * t * d := by ring
          _ = g * q + r₀ * (g * d₁) + u.1 * t * (g * d₁) := by rw [hq, hd_mul]
          _ = g * (q + r₀ * d₁) + u.1 * ((g * t) * d₁) := by ring
      rw [h1, ht_mul]
      refine dvd_add ?_ (by exact ⟨u.1 * d₁, by ring⟩)
      rw [← ht_mul]
      exact mul_dvd_mul_left g ht_dvd
    exact Nat.mod_eq_zero_of_dvd hdiv
  calc g = #(Finset.univ : Finset (Fin g)) := (Finset.card_fin g).symm
    _ = #(Finset.univ.image f) := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ #(cyclicArithProgSet (m * k) k a d ∩ residueTargetSet m k α) := by
      apply Finset.card_le_card
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      exact hf_mem u

/-- The cyclic interval $X_i = \{i, i + 1, \ldots, i + d - 1\} \pmod N$ in `ZMod N`. -/
def cyclicIntervalSet (N d : ℕ) (i : ZMod N) : Finset (ZMod N) :=
  (Finset.range d).image (fun u : ℕ ↦ i + (u : ZMod N))

theorem cyclicIntervalSet_def (N d : ℕ) (i : ZMod N) :
    cyclicIntervalSet N d i = (Finset.range d).image (fun u : ℕ ↦ i + (u : ZMod N)) := by rfl

/-- The tail interval $C = \{d - 1, d, \ldots, N - 1\}$ in `ZMod N`. -/
def tailIntervalSet (N d : ℕ) : Finset (ZMod N) :=
  (Finset.Icc (d - 1) (N - 1)).image (fun u : ℕ ↦ (u : ZMod N))

theorem tailIntervalSet_def (N d : ℕ) :
    tailIntervalSet N d = (Finset.Icc (d - 1) (N - 1)).image (fun u : ℕ ↦ (u : ZMod N)) := by rfl

/-- **Nonempty intersection lemma**: for $d, N \in \mathbb{Z}^+$ with
$d \le N$ and every $i \in \mathbb{Z}_N$, $X_i \cap C \neq \emptyset$. -/
theorem cyclicIntervalSet_inter_tailIntervalSet_nonempty {N d : ℕ} (hd0 : 0 < d) (hdN : d ≤ N)
    (i : ZMod N) : (cyclicIntervalSet N d i ∩ tailIntervalSet N d).Nonempty := by
  have : NeZero N := ⟨by omega⟩
  by_contra hnot
  rw [Finset.not_nonempty_iff_eq_empty] at hnot
  -- Show `#(cyclicIntervalSet N d i) = d` while `#(univ \ tailIntervalSet N d) ≤ d - 1`.
  have hcard_X : #(cyclicIntervalSet N d i) = d := by
    rw [cyclicIntervalSet_def, Finset.card_image_of_injOn, Finset.card_range]
    intro u₁ hu₁ u₂ hu₂ heq
    have hlt₁ : u₁ < N := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_coe.mp hu₁)) hdN
    have hlt₂ : u₂ < N := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_coe.mp hu₂)) hdN
    have hcast : (u₁ : ZMod N) = (u₂ : ZMod N) := add_left_cancel heq
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
  have hsub :
      cyclicIntervalSet N d i ⊆ (Finset.range (d - 1)).image (fun u : ℕ ↦ (u : ZMod N)) := by
    intro x hx
    have hxnot : x ∉ tailIntervalSet N d := fun hxC ↦ by
      have : x ∈ (∅ : Finset (ZMod N)) := hnot ▸ Finset.mem_inter.mpr ⟨hx, hxC⟩
      exact Finset.notMem_empty x this
    have hval_lt : x.val < d - 1 := by
      by_contra hge
      apply hxnot
      rw [tailIntervalSet_def, Finset.mem_image]
      refine ⟨x.val, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ZMod.natCast_zmod_val x⟩
      have := x.val_lt
      omega
    rw [Finset.mem_image]
    exact ⟨x.val, Finset.mem_range.mpr hval_lt, ZMod.natCast_zmod_val x⟩
  have hle : #(cyclicIntervalSet N d i) ≤ d - 1 := by
    calc #(cyclicIntervalSet N d i)
        ≤ #((Finset.range (d - 1)).image (fun u : ℕ ↦ (u : ZMod N))) := Finset.card_le_card hsub
      _ ≤ #(Finset.range (d - 1)) := Finset.card_image_le
      _ = d - 1 := Finset.card_range (d - 1)
  omega

/-! ### 2. Section 3.2: Construction of $F$, Disjointness, and Cardinality -/

/-- A single row $\{d k - \alpha, (d + 1)k - \alpha, \ldots, mk - \alpha\} \subseteq
\mathbb{Z}_{mk}$ of Construction 3.4. -/
def constructedFRow (m k d α : ℕ) : Finset (ZMod (m * k)) :=
  (Finset.Icc d m).image (fun t ↦ ((t * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k)))

theorem constructedFRow_def (m k d α : ℕ) :
    constructedFRow m k d α =
      (Finset.Icc d m).image (fun t ↦ ((t * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k))) := by rfl

@[simp]
theorem mem_constructedFRow_iff {m k d α : ℕ} {x : ZMod (m * k)} :
    x ∈ constructedFRow m k d α ↔
      ∃ t : ℕ, d ≤ t ∧ t ≤ m ∧ ((t * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k)) = x := by
  simp [constructedFRow_def, and_assoc]

/-- Monotonicity of `constructedFRow` in the starting index $d$: if $d_1 \le d_2$, then
`constructedFRow m k d₂ α ⊆ constructedFRow m k d₁ α`. -/
theorem constructedFRow_subset_of_le {m k d₁ d₂ α : ℕ} (hd : d₁ ≤ d₂) :
    constructedFRow m k d₂ α ⊆ constructedFRow m k d₁ α := by
  intro x hx
  rcases mem_constructedFRow_iff.mp hx with ⟨t, htd₂, htm, rfl⟩
  exact mem_constructedFRow_iff.mpr ⟨t, hd.trans htd₂, htm, rfl⟩

/-- The slice
$F_i = \bigcup_{\alpha = d_{\mathrm{prev}} + 1}^d \{d k - \alpha, \ldots, mk - \alpha\}$
of Construction 3.4. -/
def constructedFSlice (m k dPrev d : ℕ) : Finset (ZMod (m * k)) :=
  (Finset.Icc (dPrev + 1) d).biUnion (constructedFRow m k d)

theorem constructedFSlice_def (m k dPrev d : ℕ) :
    constructedFSlice m k dPrev d =
      (Finset.Icc (dPrev + 1) d).biUnion (constructedFRow m k d) := by rfl

@[simp]
theorem mem_constructedFSlice_iff {m k dPrev d : ℕ} {x : ZMod (m * k)} :
    x ∈ constructedFSlice m k dPrev d ↔
      ∃ α : ℕ, dPrev + 1 ≤ α ∧ α ≤ d ∧ x ∈ constructedFRow m k d α := by
  simp [constructedFSlice_def, and_assoc]

/-- The predecessor $d_{i-1}$ of $d_i \in D(mk, k)$ in the sorted listing of $D(mk, k)$ (with
$d_{-1} = 0$ when $d_0 = 1$). -/
noncomputable def prevCommonDiffGcd (m k d : ℕ) : ℕ :=
  ((commonDiffGcdSet (m * k) k).filter (· < d)).sup id

theorem prevCommonDiffGcd_def (m k d : ℕ) :
    prevCommonDiffGcd m k d = ((commonDiffGcdSet (m * k) k).filter (· < d)).sup id := by rfl

/-- The component $F_i$ associated to $d = d_i \in D(mk, k)$ in Construction 3.4. -/
noncomputable def constructedFComponent (m k d : ℕ) : Finset (ZMod (m * k)) :=
  constructedFSlice m k (prevCommonDiffGcd m k d) d

theorem constructedFComponent_def (m k d : ℕ) :
    constructedFComponent m k d = constructedFSlice m k (prevCommonDiffGcd m k d) d := by rfl

/-- The union $F = \bigcup_{i=0}^j F_i \subseteq \mathbb{Z}_{mk}$ of Construction 3.4. -/
noncomputable def constructedF (m k : ℕ) : Finset (ZMod (m * k)) :=
  (commonDiffGcdSet (m * k) k).biUnion (constructedFComponent m k)

theorem constructedF_def (m k : ℕ) :
    constructedF m k = (commonDiffGcdSet (m * k) k).biUnion (constructedFComponent m k) := by rfl

/-- The complement $B = \mathbb{Z}_{mk} \setminus F$ constructed to avoid all $k$-term cyclic
arithmetic progressions mod $mk$. -/
noncomputable def constructedB (m k : ℕ) [NeZero (m * k)] : Finset (ZMod (m * k)) :=
  Finset.univ \ constructedF m k

theorem constructedB_def (m k : ℕ) [NeZero (m * k)] :
    constructedB m k = Finset.univ \ constructedF m k := by rfl

/-- **First example after Construction 3.4** (lines 316–323): for $m = 3$ and $k = 15$,
$D(45, 15) = \{1, 3\}$, $F_0 = \{14, 29, 44\}$, $F_1 = \{42, 43\}$, and
$F = \{14, 29, 42, 43, 44\}$. -/
theorem example_constructedF_three_fifteen :
    commonDiffGcdSet (3 * 15) 15 = {1, 3} ∧
    constructedFSlice 3 15 0 1 = {14, 29, 44} ∧
    constructedFSlice 3 15 1 3 = {42, 43} ∧
    constructedFSlice 3 15 0 1 ∪ constructedFSlice 3 15 1 3 =
      ({14, 29, 42, 43, 44} : Finset (ZMod (3 * 15))) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  rw [commonDiffGcdSet_mul (by decide) (by decide)]
  decide

/-- **Second example after Construction 3.4** (lines 325–331): for $m = 10$ and $k = 9$,
$D(90, 9) = \{1, 3, 9\}$ and $F = F_0 \cup F_1 \cup F_2$ is the 38-element subset listed in
Section 3.2. -/
theorem example_constructedF_ten_nine :
    commonDiffGcdSet (10 * 9) 9 = {1, 3, 9} ∧
    constructedFSlice 10 9 0 1 ∪ constructedFSlice 10 9 1 3 ∪ constructedFSlice 10 9 3 9 =
      ({8, 17, 24, 25, 26, 33, 34, 35, 42, 43, 44, 51, 52, 53, 60, 61, 62, 69, 70, 71, 72,
        73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89} :
          Finset (ZMod (10 * 9))) := by
  refine ⟨?_, by decide⟩
  rw [commonDiffGcdSet_mul (by decide) (by decide)]
  decide

/-- Two rows `constructedFRow m k d₁ α₁` and `constructedFRow m k d₂ α₂` with
$\alpha_1 \neq \alpha_2$ ($1 \le \alpha_i \le k$, $1 \le d_i \le m$) are disjoint. -/
theorem disjoint_constructedFRow_of_ne {m k d₁ d₂ α₁ α₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hα₁ : 1 ≤ α₁) (hαk₁ : α₁ ≤ k) (hα₂ : 1 ≤ α₂) (hαk₂ : α₂ ≤ k) (hne : α₁ ≠ α₂) :
    Disjoint (constructedFRow m k d₁ α₁) (constructedFRow m k d₂ α₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases mem_constructedFRow_iff.mp hx₁ with ⟨t₁, htd₁, htm₁, rfl⟩
  rcases mem_constructedFRow_iff.mp hx₂ with ⟨t₂, htd₂, htm₂, heq⟩
  have hinj := (mul_sub_natCast_inj (hd₁.trans htd₁) htm₁ hα₁ hαk₁ (hd₂.trans htd₂) htm₂
    hα₂ hαk₂).mp heq.symm
  exact hne hinj.2

/-- **Disjointness of slices $F_{i_1}$ and $F_{i_2}$**: whenever
$d_{\mathrm{prev},1} < d_1 \le d_{\mathrm{prev},2} < d_2 \le k$, the slices
`constructedFSlice m k dPrev1 d1` and `constructedFSlice m k dPrev2 d2` are disjoint. -/
theorem disjoint_constructedFSlice {m k dPrev₁ d₁ dPrev₂ d₂ : ℕ} (hd₁ : dPrev₁ < d₁)
    (h12 : d₁ ≤ dPrev₂) (hd₂ : dPrev₂ < d₂) (hdk : d₂ ≤ k) :
    Disjoint (constructedFSlice m k dPrev₁ d₁) (constructedFSlice m k dPrev₂ d₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases mem_constructedFSlice_iff.mp hx₁ with ⟨α₁, hα₁_lo, hα₁_hi, hxrow₁⟩
  rcases mem_constructedFSlice_iff.mp hx₂ with ⟨α₂, hα₂_lo, hα₂_hi, hxrow₂⟩
  have h1 : 1 ≤ d₁ := by omega
  have h2 : 1 ≤ d₂ := by omega
  have ha1 : 1 ≤ α₁ := by omega
  have hak1 : α₁ ≤ k := by omega
  have ha2 : 1 ≤ α₂ := by omega
  have hak2 : α₂ ≤ k := by omega
  have hne : α₁ ≠ α₂ := by omega
  have hdisj := disjoint_constructedFRow_of_ne (m := m) h1 h2 ha1 hak1 ha2 hak2 hne
  exact Finset.disjoint_left.mp hdisj hxrow₁ hxrow₂

/-- For any $d \in D(mk, k)$ ($m > 0, k \ge 3$), `prevCommonDiffGcd m k d < d`. -/
theorem prevCommonDiffGcd_lt {m k d : ℕ} (hm : 0 < m) (hk : 3 ≤ k)
    (hd : d ∈ commonDiffGcdSet (m * k) k) : prevCommonDiffGcd m k d < d := by
  rcases (mem_commonDiffGcdSet_mul_iff hm hk).mp hd with ⟨hd1, _, _⟩
  rw [prevCommonDiffGcd_def, Finset.sup_lt_iff hd1]
  intro g hg
  exact (Finset.mem_filter.mp hg).2

/-- If $d_1, d_2 \in D(mk, k)$ with $d_1 < d_2$, then
$d_1 \le \mathrm{prevCommonDiffGcd}(m, k, d_2)$. -/
theorem le_prevCommonDiffGcd_of_lt {m k d₁ d₂ : ℕ} (hd₁ : d₁ ∈ commonDiffGcdSet (m * k) k)
    (hlt : d₁ < d₂) : d₁ ≤ prevCommonDiffGcd m k d₂ := by
  rw [prevCommonDiffGcd_def]
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hd₁, hlt⟩)

/-- **Disjointness of $F_{i_1}$ and $F_{i_2}$**: for any distinct
$d_1, d_2 \in D(mk, k)$ ($m > 0, k \ge 3$), `constructedFComponent m k d₁` and
`constructedFComponent m k d₂` are disjoint. -/
theorem disjoint_constructedFComponent {m k d₁ d₂ : ℕ} (hm : 0 < m) (hk : 3 ≤ k)
    (hd₁ : d₁ ∈ commonDiffGcdSet (m * k) k) (hd₂ : d₂ ∈ commonDiffGcdSet (m * k) k)
    (hne : d₁ ≠ d₂) :
    Disjoint (constructedFComponent m k d₁) (constructedFComponent m k d₂) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdk₂ : d₂ ≤ k :=
      Nat.le_of_dvd (by omega) ((mem_commonDiffGcdSet_mul_iff hm hk).mp hd₂).2.2
    exact disjoint_constructedFSlice (prevCommonDiffGcd_lt hm hk hd₁)
      (le_prevCommonDiffGcd_of_lt hd₁ hlt) (prevCommonDiffGcd_lt hm hk hd₂) hdk₂
  · have hdk₁ : d₁ ≤ k :=
      Nat.le_of_dvd (by omega) ((mem_commonDiffGcdSet_mul_iff hm hk).mp hd₁).2.2
    exact (disjoint_constructedFSlice (prevCommonDiffGcd_lt hm hk hd₂)
      (le_prevCommonDiffGcd_of_lt hd₂ hgt) (prevCommonDiffGcd_lt hm hk hd₁) hdk₁).symm

/-- Cardinality of a single row `constructedFRow m k d α`: for $1 \le d \le m$ and
$1 \le \alpha \le k$, `#(constructedFRow m k d α) = m - d + 1`. -/
theorem card_constructedFRow {m k d α : ℕ} (hd1 : 1 ≤ d) (hdm : d ≤ m) (hα1 : 1 ≤ α)
    (hαk : α ≤ k) : #(constructedFRow m k d α) = m - d + 1 := by
  rw [constructedFRow_def, Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
    exact ((mul_sub_natCast_inj (hd1.trans ht₁.1) ht₁.2 hα1 hαk (hd1.trans ht₂.1) ht₂.2
      hα1 hαk).mp heq).1

/-- Cardinality of a slice `constructedFSlice m k dPrev d`: for $d_{\mathrm{prev}} \le d \le m$
with $1 \le d \le k$, `#(constructedFSlice m k dPrev d) = (d - dPrev) * (m - d + 1)`. -/
theorem card_constructedFSlice {m k dPrev d : ℕ} (hd1 : 1 ≤ d) (hdm : d ≤ m) (hdk : d ≤ k)
    (hle : dPrev ≤ d) : #(constructedFSlice m k dPrev d) = (d - dPrev) * (m - d + 1) := by
  rw [constructedFSlice_def, Finset.card_biUnion]
  · have hcongr :
        ∑ α ∈ Finset.Icc (dPrev + 1) d, #(constructedFRow m k d α) =
          ∑ _α ∈ Finset.Icc (dPrev + 1) d, (m - d + 1) := by
      apply Finset.sum_congr rfl
      intro α hα
      rw [Finset.mem_Icc] at hα
      exact card_constructedFRow hd1 hdm (by omega) (hα.2.trans hdk)
    rw [hcongr, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    congr 1
    omega
  · intro α₁ hα₁ α₂ hα₂ hne
    simp only [Finset.mem_coe, Finset.mem_Icc] at hα₁ hα₂
    exact disjoint_constructedFRow_of_ne hd1 hd1 (by omega) (hα₁.2.trans hdk)
      (by omega) (hα₂.2.trans hdk) hne

/-- Cardinality of `constructedFComponent m k d` for $d \in D(mk, k)$ ($m > 0, k \ge 3$):
`|F_i| = (d_i - d_{i-1})(m - d_i + 1)`. -/
theorem card_constructedFComponent {m k d : ℕ} (hm : 0 < m) (hk : 3 ≤ k)
    (hd : d ∈ commonDiffGcdSet (m * k) k) :
    #(constructedFComponent m k d) = (d - prevCommonDiffGcd m k d) * (m - d + 1) := by
  rcases (mem_commonDiffGcdSet_mul_iff hm hk).mp hd with ⟨hd1, hdm, hddvd⟩
  have hdk : d ≤ k := Nat.le_of_dvd (by omega) hddvd
  have hlt := prevCommonDiffGcd_lt hm hk hd
  exact card_constructedFSlice hd1 hdm hdk hlt.le

/-- **Cardinality of $F$**: for $m > 0$ and $k \ge 3$,
$|F| = \sum_{d \in D(mk, k)} (d - d_{\mathrm{prev}})(m - d + 1)$. -/
theorem card_constructedF {m k : ℕ} (hm : 0 < m) (hk : 3 ≤ k) :
    #(constructedF m k) =
      ∑ d ∈ commonDiffGcdSet (m * k) k, (d - prevCommonDiffGcd m k d) * (m - d + 1) := by
  rw [constructedF_def, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro d hd
    exact card_constructedFComponent hm hk hd
  · intro d₁ hd₁ d₂ hd₂ hne
    exact disjoint_constructedFComponent hm hk hd₁ hd₂ hne

/-- A sequence $d : \mathbb{N} \to \mathbb{N}$ is a *sorted enumeration of $D(mk, k)$ with
$d_{-1} = 0$* (shifted by $1$ so $d(0) = d_{-1} = 0$ and $d(i + 1) = d_i$ for $0 \le i \le j$) if
$d(0) = 0$, $d$ is strictly increasing on $\{0, \ldots, j + 1\}$, and
$\{d(1), \ldots, d(j + 1)\} = D(mk, k)$. -/
def IsSortedCommonDiffGcdEnum (m k j : ℕ) (d : ℕ → ℕ) : Prop :=
  d 0 = 0 ∧
  (∀ i₁ ≤ j + 1, ∀ i₂ ≤ j + 1, i₁ < i₂ → d i₁ < d i₂) ∧
  (Finset.range (j + 1)).image (fun i ↦ d (i + 1)) = commonDiffGcdSet (m * k) k

theorem isSortedCommonDiffGcdEnum_def (m k j : ℕ) (d : ℕ → ℕ) :
    IsSortedCommonDiffGcdEnum m k j d =
      (d 0 = 0 ∧
       (∀ i₁ ≤ j + 1, ∀ i₂ ≤ j + 1, i₁ < i₂ → d i₁ < d i₂) ∧
       (Finset.range (j + 1)).image (fun i ↦ d (i + 1)) = commonDiffGcdSet (m * k) k) := by rfl

/-- Under a sorted enumeration $d$ of $D(mk, k)$ with $d(0) = 0$, for every $i \le j$,
`prevCommonDiffGcd m k (d (i + 1)) = d i`. -/
theorem IsSortedCommonDiffGcdEnum.prevCommonDiffGcd_eq {m k j : ℕ} {d : ℕ → ℕ}
    (henum : IsSortedCommonDiffGcdEnum m k j d) {i : ℕ} (hi : i < j + 1) :
    prevCommonDiffGcd m k (d (i + 1)) = d i := by
  rcases henum with ⟨hd0, hmono, himg⟩
  rw [prevCommonDiffGcd_def, ← himg]
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro g hg
    dsimp [id]
    rcases Finset.mem_filter.mp hg with ⟨hg_mem, hg_lt⟩
    rcases Finset.mem_image.mp hg_mem with ⟨u, hu, rfl⟩
    rw [Finset.mem_range] at hu
    have hul : u < i := by
      by_contra hnot
      have hle : i + 1 ≤ u + 1 := by omega
      rcases eq_or_lt_of_le hle with heq | hlt
      · have : u = i := by omega
        subst this
        exact lt_irrefl _ hg_lt
      · have := hmono (i + 1) (by omega) (u + 1) (by omega) hlt
        omega
    have hle_i : u + 1 ≤ i := by omega
    rcases eq_or_lt_of_le hle_i with heq | hlt
    · rw [heq]
    · exact (hmono (u + 1) (by omega) i (by omega) hlt).le
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [hd0]
      exact Nat.zero_le _
    · apply Finset.le_sup (f := id)
      rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨i - 1, Finset.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hi0]⟩, ?_⟩
      exact hmono i (by omega) (i + 1) (by omega) (by omega)

/-- **Cardinality of $F$ in indexed notation**: under a sorted enumeration
$D(mk, k) = \{d_0 < d_1 < \cdots < d_j\}$ with $d_{-1} = 0$,
$|F| = \sum_{i=0}^j (d_i - d_{i-1})(m - d_i + 1)$. -/
theorem card_constructedF_of_sorted {m k j : ℕ} {d : ℕ → ℕ} (hm : 0 < m) (hk : 3 ≤ k)
    (henum : IsSortedCommonDiffGcdEnum m k j d) :
    #(constructedF m k) =
      ∑ i ∈ Finset.range (j + 1), (d (i + 1) - d i) * (m - d (i + 1) + 1) := by
  rw [card_constructedF hm hk, ← henum.2.2, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [henum.prevCommonDiffGcd_eq (Finset.mem_range.mp hi)]
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    dsimp at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := henum.2.1 (i₁ + 1) (by omega) (i₂ + 1) (by omega) (by omega)
      omega
    · have := henum.2.1 (i₂ + 1) (by omega) (i₁ + 1) (by omega) (by omega)
      omega

/-! ### 3. Section 3.3: Proof of Theorem 1.3 -/

/-- For every $g \in D(mk, k)$ and every $\alpha \in \{1, \ldots, g\}$,
`constructedFRow m k g α ⊆ constructedF m k`. -/
theorem constructedFRow_subset_constructedF {m k g α : ℕ}
    (hg : g ∈ commonDiffGcdSet (m * k) k) (hα1 : 1 ≤ α) (hαg : α ≤ g) :
    constructedFRow m k g α ⊆ constructedF m k := by
  -- Let `d_q` be the smallest element of `D(mk, k)` that is `≥ α`.
  let S := (commonDiffGcdSet (m * k) k).filter (α ≤ ·)
  have hS_ne : S.Nonempty := ⟨g, Finset.mem_filter.mpr ⟨hg, hαg⟩⟩
  let dq := S.min' hS_ne
  have hdq_S : dq ∈ S := Finset.min'_mem S hS_ne
  rcases Finset.mem_filter.mp hdq_S with ⟨hdq_D, hα_dq⟩
  have hdq_le_g : dq ≤ g := Finset.min'_le S g (Finset.mem_filter.mpr ⟨hg, hαg⟩)
  have hprev_lt_α : prevCommonDiffGcd m k dq < α := by
    rw [prevCommonDiffGcd_def, Finset.sup_lt_iff hα1]
    intro d' hd'
    dsimp [id]
    rcases Finset.mem_filter.mp hd' with ⟨hd'_D, hd'_lt⟩
    by_contra hge
    have hd'_S : d' ∈ S := Finset.mem_filter.mpr ⟨hd'_D, by omega⟩
    have := Finset.min'_le S d' hd'_S
    omega
  intro x hx
  have hx_dq : x ∈ constructedFRow m k dq α := constructedFRow_subset_of_le hdq_le_g hx
  rw [constructedF_def, Finset.mem_biUnion]
  refine ⟨dq, hdq_D, ?_⟩
  rw [constructedFComponent_def, mem_constructedFSlice_iff]
  exact ⟨α, by omega, hα_dq, hx_dq⟩

/-- Every $k$-term cyclic arithmetic progression $A$ mod $mk$ ($m > 0, k \ge 3$) intersects
`constructedF m k`. -/
theorem inter_constructedF_nonempty_of_isCyclicArithProg {m k : ℕ} {A : Finset (ZMod (m * k))}
    (hm : 0 < m) (hk : 3 ≤ k) (hA : IsCyclicArithProg (m * k) k A) :
    (A ∩ constructedF m k).Nonempty := by
  rcases isCyclicArithProg_iff.mp hA with ⟨d, hdA⟩
  set g := Nat.gcd d k
  have hg_D : g ∈ commonDiffGcdSet (m * k) k :=
    mem_commonDiffGcdSet_iff.mpr ⟨d, ⟨A, hdA⟩, rfl⟩
  rcases (mem_commonDiffGcdSet_mul_iff hm hk).mp hg_D with ⟨hg1, hgm, hgdvd⟩
  have hgk : g ≤ k := Nat.le_of_dvd (by omega) hgdvd
  obtain ⟨α, hα1, hαg, hcard_inter⟩ :=
    exists_le_card_inter_residueTargetSet_of_isCyclicArithProgWithDiff hm hk hdA
  have hαk : α ≤ k := hαg.trans hgk
  -- `residueTargetSet m k α` is the union of the first `g - 1` elements and
  -- `constructedFRow m k g α`.
  let prefixSet : Finset (ZMod (m * k)) :=
    (Finset.Icc 1 (g - 1)).image (fun j ↦ ((j * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k)))
  have hcard_pref : #prefixSet ≤ g - 1 := by
    calc #prefixSet ≤ #(Finset.Icc 1 (g - 1)) := Finset.card_image_le
      _ = g - 1 := by rw [Nat.card_Icc]; omega
  have hnot_sub : ¬ (A ∩ residueTargetSet m k α) ⊆ prefixSet := by
    intro hsub
    have := (Finset.card_le_card hsub).trans hcard_pref
    omega
  obtain ⟨x, hx_inter, hx_not_pref⟩ := Finset.not_subset.mp hnot_sub
  rcases Finset.mem_inter.mp hx_inter with ⟨hxA, hxS⟩
  rcases mem_residueTargetSet_iff.mp hxS with ⟨j, hj1, hjm, rfl⟩
  have hjg : g ≤ j := by
    by_contra hlt
    apply hx_not_pref
    rw [Finset.mem_image]
    exact ⟨j, Finset.mem_Icc.mpr ⟨hj1, by omega⟩, rfl⟩
  have hx_row : ((j * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k)) ∈ constructedFRow m k g α :=
    mem_constructedFRow_iff.mpr ⟨j, hjg, hjm, rfl⟩
  have hx_F : ((j * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k)) ∈ constructedF m k :=
    constructedFRow_subset_constructedF hg_D hα1 hαg hx_row
  exact ⟨_, Finset.mem_inter.mpr ⟨hxA, hx_F⟩⟩

/-- The set $B = \mathbb{Z}_{mk} \setminus F$ constructed via Construction 3.4 contains no $k$-term
cyclic arithmetic progressions mod $mk$ ($m > 0, k \ge 3$). -/
theorem isAPFree_constructedB {m k : ℕ} [NeZero (m * k)] (hm : 0 < m) (hk : 3 ≤ k) :
    IsAPFree (m * k) k (constructedB m k) := by
  rw [isAPFree_iff]
  intro A hA hsub
  obtain ⟨x, hx⟩ := inter_constructedF_nonempty_of_isCyclicArithProg hm hk hA
  rcases Finset.mem_inter.mp hx with ⟨hxA, hxF⟩
  have hxB : x ∈ constructedB m k := hsub hxA
  rw [constructedB_def, Finset.mem_sdiff] at hxB
  exact hxB.2 hxF

/-- Cardinality of $B = \mathbb{Z}_{mk} \setminus F$:
$|B| = mk - \sum_{d \in D(mk, k)} (d - d_{\mathrm{prev}})(m - d + 1)$. -/
theorem card_constructedB {m k : ℕ} [NeZero (m * k)] (hm : 0 < m) (hk : 3 ≤ k) :
    #(constructedB m k) =
      m * k - ∑ d ∈ commonDiffGcdSet (m * k) k, (d - prevCommonDiffGcd m k d) * (m - d + 1) := by
  rw [constructedB_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    ZMod.card, card_constructedF hm hk]

/-- **Main bounds on $b(mk, k)$**: for $m, k \in \mathbb{Z}^+$ with
$k \ge 3$,
$$mk - \sum_{d \in D(mk, k)} (d - d_{\mathrm{prev}})(m - d + 1) \le b(mk, k) \le mk - m.$$ -/
theorem main_theorem_maxAPFreeSize_bounds {m k : ℕ} (hm : 0 < m) (hk : 3 ≤ k) :
    m * k - ∑ d ∈ commonDiffGcdSet (m * k) k, (d - prevCommonDiffGcd m k d) * (m - d + 1) ≤
      maxAPFreeSize (m * k) k ∧
    maxAPFreeSize (m * k) k ≤ m * k - m := by
  have : NeZero (m * k) := ⟨(Nat.mul_pos hm (by omega)).ne'⟩
  refine ⟨?_, maxAPFreeSize_mul_le hm hk⟩
  rw [← card_constructedB hm hk]
  exact (isAPFree_constructedB hm hk).card_le_maxAPFreeSize

/-- **Main bounds on $b(mk, k)$ in indexed notation**: suppose
$D(mk, k) = \{d_0, d_1, \ldots, d_j\}$ with $d_{-1} = 0 < d_0 < \cdots < d_j$. Then
$$mk - \sum_{i=0}^j (d_i - d_{i-1})(m - d_i + 1) \le b(mk, k) \le mk - m.$$ -/
theorem main_theorem_maxAPFreeSize_bounds_of_sorted {m k j : ℕ} {d : ℕ → ℕ}
    (hm : 0 < m) (hk : 3 ≤ k) (henum : IsSortedCommonDiffGcdEnum m k j d) :
    m * k - ∑ i ∈ Finset.range (j + 1), (d (i + 1) - d i) * (m - d (i + 1) + 1) ≤
      maxAPFreeSize (m * k) k ∧
    maxAPFreeSize (m * k) k ≤ m * k - m := by
  have : NeZero (m * k) := ⟨(Nat.mul_pos hm (by omega)).ne'⟩
  refine ⟨?_, maxAPFreeSize_mul_le hm hk⟩
  have hB := (isAPFree_constructedB hm hk).card_le_maxAPFreeSize
  rw [constructedB_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    ZMod.card, card_constructedF_of_sorted hm hk henum] at hB
  exact hB

/-! ### 4. Section 3.4: Examples & Applications -/

/-- **First example of Section 3.4** (lines 401–403): for $m = 3$ and $k = 4$,
$D(12, 4) = \{1, 2\}$ and $7 \le b(12, 4) \le 9$. -/
theorem example_bounds_three_four :
    commonDiffGcdSet (3 * 4) 4 = {1, 2} ∧
    7 ≤ maxAPFreeSize (3 * 4) 4 ∧ maxAPFreeSize (3 * 4) 4 ≤ 9 := by
  let d : ℕ → ℕ := fun i ↦ match i with | 0 => 0 | 1 => 1 | _ => 2
  have hD : commonDiffGcdSet (3 * 4) 4 = {1, 2} := by
    rw [commonDiffGcdSet_mul (by decide) (by decide)]
    decide
  have henum : IsSortedCommonDiffGcdEnum 3 4 1 d := by
    rw [isSortedCommonDiffGcdEnum_def, hD]
    refine ⟨rfl, ?_, by decide⟩
    decide
  have hb := main_theorem_maxAPFreeSize_bounds_of_sorted (m := 3) (k := 4) (by decide) (by decide)
    henum
  have hsum : (3 * 4 - ∑ i ∈ Finset.range (1 + 1), (d (i + 1) - d i) * (3 - d (i + 1) + 1)) = 7 :=
    by decide
  rw [hsum] at hb
  exact ⟨hD, hb.1, hb.2⟩

/-- **Second example of Section 3.4** (lines 405–407): for $m = k = 9$,
$D(81, 9) = \{1, 3, 9\}$ and $52 \le b(81, 9) \le 72$. -/
theorem example_bounds_nine_nine :
    commonDiffGcdSet (9 * 9) 9 = {1, 3, 9} ∧
    52 ≤ maxAPFreeSize (9 * 9) 9 ∧ maxAPFreeSize (9 * 9) 9 ≤ 72 := by
  let d : ℕ → ℕ := fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 9
  have hD : commonDiffGcdSet (9 * 9) 9 = {1, 3, 9} := by
    rw [commonDiffGcdSet_mul (by decide) (by decide)]
    decide
  have henum : IsSortedCommonDiffGcdEnum 9 9 2 d := by
    rw [isSortedCommonDiffGcdEnum_def, hD]
    refine ⟨rfl, ?_, by decide⟩
    decide
  have hb := main_theorem_maxAPFreeSize_bounds_of_sorted (m := 9) (k := 9) (by decide) (by decide)
    henum
  have hsum : (9 * 9 - ∑ i ∈ Finset.range (2 + 1), (d (i + 1) - d i) * (9 - d (i + 1) + 1)) = 52 :=
    by decide
  rw [hsum] at hb
  exact ⟨hD, hb.1, hb.2⟩

/-- **Second part of Berglund's Proposition (`\label{prop:1.1}` & Section 3.4 restatement)**:
if $D(mk, k) = \{1\}$ (with $m > 0$ and $k \ge 3$), then $b(mk, k) = mk - m$. -/
theorem maxAPFreeSize_mul_eq_of_commonDiffGcdSet_eq_singleton {m k : ℕ} (hm : 0 < m) (hk : 3 ≤ k)
    (hD : commonDiffGcdSet (m * k) k = {1}) :
    maxAPFreeSize (m * k) k = m * k - m := by
  have hb := main_theorem_maxAPFreeSize_bounds hm hk
  have hprev : prevCommonDiffGcd m k 1 = 0 := by
    rw [prevCommonDiffGcd_def, hD]
    decide
  rw [hD, Finset.sum_singleton, hprev] at hb
  omega

/-- **Divisor criterion for $b(mk, k) = mk - m$**: for $m, k \in \mathbb{Z}^+$ with $k \ge 3$,
$b(mk, k) = mk - m$ if and only if every divisor of $k$ greater than $1$ is strictly greater than
$m$. -/
theorem maxAPFreeSize_mul_eq_iff_forall_dvd_gt {m k : ℕ} (hm : 0 < m) (hk : 3 ≤ k) :
    maxAPFreeSize (m * k) k = m * k - m ↔ ∀ g : ℕ, 1 < g → g ∣ k → m < g := by
  refine ⟨fun heq g hg1 hgdvd ↦ ?_, fun hdiv ↦ ?_⟩
  · by_contra hle
    have hgm : g ≤ m := by omega
    have hg_mem : g ∈ commonDiffGcdSet (m * k) k :=
      (mem_commonDiffGcdSet_mul_iff hm hk).mpr ⟨by omega, hgm, hgdvd⟩
    have h1_mem : 1 ∈ commonDiffGcdSet (m * k) k := one_mem_commonDiffGcdSet_mul hm hk
    have hcard : 1 < #(commonDiffGcdSet (m * k) k) :=
      Finset.one_lt_card.mpr ⟨1, h1_mem, g, hg_mem, by omega⟩
    have hlt := maxAPFreeSize_mul_lt_of_one_lt_card_commonDiffGcdSet hm hk hcard
    omega
  · apply maxAPFreeSize_mul_eq_of_commonDiffGcdSet_eq_singleton hm hk
    ext g
    rw [mem_commonDiffGcdSet_mul_iff hm hk, Finset.mem_singleton]
    refine ⟨fun ⟨hg1, hgm, hgdvd⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨le_rfl, hm, one_dvd k⟩⟩
    by_contra hne
    have hgt : m < g := hdiv g (by omega) hgdvd
    omega

/-- Remark 1.1 (lines 136–138): for $k \ge 3$, $D(2k, k) = \{1\}$ if and only if $k$ is odd. -/
theorem commonDiffGcdSet_two_mul_eq_singleton_iff_odd {k : ℕ} (hk : 3 ≤ k) :
    commonDiffGcdSet (2 * k) k = {1} ↔ Odd k := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  refine ⟨fun hD h2 ↦ ?_, fun hnot2 ↦ ?_⟩
  · have hmem : 2 ∈ commonDiffGcdSet (2 * k) k :=
      (mem_commonDiffGcdSet_mul_iff (by decide) hk).mpr ⟨by decide, le_rfl, h2⟩
    rw [hD, Finset.mem_singleton] at hmem
    omega
  · ext g
    rw [mem_commonDiffGcdSet_mul_iff (by decide) hk, Finset.mem_singleton]
    refine ⟨fun ⟨hg1, hg2, hgdvd⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨le_rfl, by decide, one_dvd k⟩⟩
    have : g = 1 ∨ g = 2 := by omega
    rcases this with rfl | rfl
    · rfl
    · exact False.elim (hnot2 hgdvd)

/-- Remark 1.1 (lines 136–138): for $k \ge 3$, $D(2k, k) = \{1, 2\}$ if and only if $k$ is even. -/
theorem commonDiffGcdSet_two_mul_eq_pair_iff_even {k : ℕ} (hk : 3 ≤ k) :
    commonDiffGcdSet (2 * k) k = {1, 2} ↔ Even k := by
  rw [even_iff_two_dvd]
  refine ⟨fun hD ↦ ?_, fun h2 ↦ ?_⟩
  · have hmem : 2 ∈ commonDiffGcdSet (2 * k) k := by rw [hD]; simp
    exact ((mem_commonDiffGcdSet_mul_iff (by decide) hk).mp hmem).2.2
  · ext g
    rw [mem_commonDiffGcdSet_mul_iff (by decide) hk, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hg1, hg2, _⟩ ↦ by omega, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨le_rfl, by decide, one_dvd k⟩
    · exact ⟨by decide, le_rfl, h2⟩

/-- **Berglund's formula for $b(2k, k)$ when $D(2k, k) = \{1\}$ (Proposition 1.2, lines 129–134)**:
if $D(2k, k) = \{1\}$ ($k \ge 3$), then $b(2k, k) = 2k - 2$. -/
theorem maxAPFreeSize_two_mul_of_commonDiffGcdSet_eq_singleton {k : ℕ} (hk : 3 ≤ k)
    (hD : commonDiffGcdSet (2 * k) k = {1}) :
    maxAPFreeSize (2 * k) k = 2 * k - 2 :=
  maxAPFreeSize_mul_eq_of_commonDiffGcdSet_eq_singleton (by decide) hk hD

/-- **Berglund's formula for $b(2k, k)$ when $D(2k, k) = \{1, 2\}$ (Proposition 1.2,
lines 129–134)**: if $D(2k, k) = \{1, 2\}$ ($k \ge 3$), then $b(2k, k) = 2k - 3$. -/
theorem maxAPFreeSize_two_mul_of_commonDiffGcdSet_eq_pair {k : ℕ} (hk : 3 ≤ k)
    (hD : commonDiffGcdSet (2 * k) k = {1, 2}) :
    maxAPFreeSize (2 * k) k = 2 * k - 3 := by
  have hcard : 1 < #(commonDiffGcdSet (2 * k) k) := by rw [hD]; decide
  have hlt := maxAPFreeSize_mul_lt_of_one_lt_card_commonDiffGcdSet (by decide) hk hcard
  have hb := (main_theorem_maxAPFreeSize_bounds (m := 2) (k := k) (by decide) hk).1
  have hprev1 : prevCommonDiffGcd 2 k 1 = 0 := by
    rw [prevCommonDiffGcd_def, hD]; decide
  have hprev2 : prevCommonDiffGcd 2 k 2 = 1 := by
    rw [prevCommonDiffGcd_def, hD]; decide
  rw [hD, Finset.sum_pair (by decide), hprev1, hprev2] at hb
  omega

/-- For any prime $p \ge 3$, $D(p^2, p) = \{1, p\}$. -/
theorem commonDiffGcdSet_sq_of_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    commonDiffGcdSet (p * p) p = {1, p} := by
  ext g
  rw [mem_commonDiffGcdSet_mul_iff hp.pos hp3, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hg1, _, hgdvd⟩ ↦ (hp.eq_one_or_self_of_dvd g hgdvd), ?_⟩
  rintro (rfl | rfl)
  · exact ⟨le_rfl, hp.pos, one_dvd p⟩
  · exact ⟨hp.pos, le_rfl, dvd_rfl⟩

/-- **Bounds on $b(p^2, p)$ for prime $p \ge 3$ (Proposition 3.7, lines 425–439)**:
if $p \ge 3$ is prime, then $(p - 1)^2 \le b(p^2, p) \le p(p - 1)$ (and in fact
$b(p^2, p) < p(p - 1)$). -/
theorem maxAPFreeSize_sq_bounds_of_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (p - 1) ^ 2 ≤ maxAPFreeSize (p * p) p ∧
    maxAPFreeSize (p * p) p < p * (p - 1) ∧
    maxAPFreeSize (p * p) p ≤ p * (p - 1) := by
  have hD := commonDiffGcdSet_sq_of_prime hp hp3
  have hne : (1 : ℕ) ≠ p := by omega
  have hcard : 1 < #(commonDiffGcdSet (p * p) p) := by
    rw [hD, Finset.card_pair hne]
    omega
  have hlt := maxAPFreeSize_mul_lt_of_one_lt_card_commonDiffGcdSet hp.pos hp3 hcard
  have hsub : p * p - p = p * (p - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  rw [hsub] at hlt
  have hb := (main_theorem_maxAPFreeSize_bounds (m := p) (k := p) hp.pos hp3).1
  have hprev1 : prevCommonDiffGcd p p 1 = 0 := by
    rw [prevCommonDiffGcd_def, hD]
    have hfilt : ({1, p} : Finset ℕ).filter (· < 1) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false]
      omega
    rw [hfilt, Finset.sup_empty]
    rfl
  have hprevp : prevCommonDiffGcd p p p = 1 := by
    rw [prevCommonDiffGcd_def, hD]
    have hfilt : ({1, p} : Finset ℕ).filter (· < p) = {1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hfilt, Finset.sup_singleton, id_eq]
  rw [hD, Finset.sum_pair hne, hprev1, hprevp] at hb
  have hsq : p * p - ((1 - 0) * (p - 1 + 1) + (p - 1) * (p - p + 1)) = (p - 1) ^ 2 := by
    have hsub1 : (1 - 0) * (p - 1 + 1) + (p - 1) * (p - p + 1) = p + (p - 1) := by
      rw [Nat.sub_self, zero_add, mul_one]
      omega
    rw [hsub1]
    set q := p - 1
    have hpq : p = q + 1 := by omega
    have h1 : p * p = q ^ 2 + (p + q) := by
      rw [hpq]
      ring
    rw [h1, Nat.add_sub_cancel]
  rw [hsq] at hb
  exact ⟨hb, hlt, hlt.le⟩

end Papers.arxiv_2509_07926

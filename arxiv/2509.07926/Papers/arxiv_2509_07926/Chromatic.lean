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

public import Papers.arxiv_2509_07926.Bounds

/-!
# Chromatic Number $\chi(mk, k)$ for $k > m$ and Alternating Partition of $F$

Formalizes the first part of Section 4.1 (`\label{sec:implications}`: Chromatic Number
$\chi(mk, k)$) of Benjamin Liber, *On the Independence Numbers of the Cyclic Van der Waerden
Hypergraphs* (`arXiv:2509.07926v2`), including cyclic differences, cycling progressions, the exact
evaluation $\chi(mk, k) = 2$ for $k > m$ (Proposition 4.1), the block and
order structure of Construction 3.4, and the alternating segment partition $F = F' \cup F''$ of
Lemma 4.2.

## Main declarations

- `Papers.arxiv_2509_07926.cyclicDiff`, `Papers.arxiv_2509_07926.example_cyclicDiff_eight`:
  the cyclic difference $(\alpha - \beta) \pmod N$ for $\alpha < \beta$ in $\mathbb{Z}_N$.
- `Papers.arxiv_2509_07926.ProgCycles`, `Papers.arxiv_2509_07926.example_progCycles_eight`:
  whether a progression $(t + i d)_{0 \le i < k}$ in $\mathbb{Z}_N$ cycles when ordered in
  $\mathbb{Z}$.
- `Papers.arxiv_2509_07926.blockMaxDivisor`,
  `Papers.arxiv_2509_07926.mem_constructedF_iff_val_mod`: block-by-block characterization of
  $F = \mathrm{constructedF}(m, k)$.
- `Papers.arxiv_2509_07926.isAPFree_constructedF_of_lt`,
  `Papers.arxiv_2509_07926.cyclicChromaticNum_mul_eq_two_of_lt`:
  for $m \in \mathbb{Z}^+$ and $k > m$ ($k \ge 3$), $F$ is AP-free and $\chi(mk, k) = 2$.
- `Papers.arxiv_2509_07926.rankInFinset`, `Papers.arxiv_2509_07926.altPartFirst`,
  `Papers.arxiv_2509_07926.altPartSecond`: the alternating partition of $F$ into consecutive
  segments of length $\lfloor k / 2 \rfloor$.
- `Papers.arxiv_2509_07926.constructedFZero`,
  `Papers.arxiv_2509_07926.not_constructedFZero_subset_altPartFirst`,
  `Papers.arxiv_2509_07926.not_constructedFZero_subset_altPartSecond`:
  neither $F'$ nor $F''$ contains all elements of $F_0 = \{k - 1, 2k - 1, \ldots, k^2 - 1\}$.

## Source correspondence

- Lines 449–455: `cyclicDiff`, `example_cyclicDiff_eight`, `ProgCycles`,
  `example_progCycles_eight`.
- `\label{prop:4.1new}` (lines 459–475): `isAPFree_constructedF_of_lt`,
  `cyclicChromaticNum_mul_eq_two_of_lt`.
- `\label{lem:partF}` & Remark (lines 481–499): `rankInFinset`, `altPartFirst`, `altPartSecond`,
  `not_constructedFZero_subset_altPartFirst`, `not_constructedFZero_subset_altPartSecond`.

## Formalization Notes

None in this module.
-/

public section

open scoped Finset

namespace Papers.arxiv_2509_07926

/-! ### 1. Cyclic Difference and Cycling Progressions (Section 4.1 Preliminaries) -/

/-- The *cyclic difference* $(\alpha - \beta) \pmod N$ between two elements $\alpha, \beta \in
\mathbb{Z}_N$ (defined on page 9, line 449 for $\alpha < \beta$ in $\mathbb{Z}$). -/
def cyclicDiff (N : ℕ) (α β : ZMod N) : ZMod N :=
  α - β

theorem cyclicDiff_def (N : ℕ) (α β : ZMod N) :
    cyclicDiff N α β = α - β := by rfl

/-- Example on line 449: in $\mathbb{Z}_8$, the cyclic difference between $2$ and $7$ ($2 < 7$) is
$3$. -/
theorem example_cyclicDiff_eight :
    (2 : ZMod 8).val < (7 : ZMod 8).val ∧ cyclicDiff 8 2 7 = 3 := by
  decide

/-- A $k$-term progression $(t + i d)_{0 \le i < k}$ in $\mathbb{Z}_N$ *does not cycle* if its
integer representatives $(t + i d).\mathrm{val}$ are already in strictly increasing order
$a_0 < a_1 < \cdots < a_{k-1}$ in $\mathbb{Z}$ (so the sorting permutation $\sigma$ is the
identity), and *cycles* otherwise (page 9, line 451). -/
def ProgCycles (N k : ℕ) (t : ZMod N) (d : ℕ) : Prop :=
  ∃ i₁ : Fin k, ∃ i₂ : Fin k, i₁ < i₂ ∧
    ¬ (t + (i₁.1 : ℕ) • (d : ZMod N)).val < (t + (i₂.1 : ℕ) • (d : ZMod N)).val

theorem progCycles_def (N k : ℕ) (t : ZMod N) (d : ℕ) :
    ProgCycles N k t d =
      (∃ i₁ : Fin k, ∃ i₂ : Fin k, i₁ < i₂ ∧
        ¬ (t + (i₁.1 : ℕ) • (d : ZMod N)).val < (t + (i₂.1 : ℕ) • (d : ZMod N)).val) := by rfl

instance instDecidableProgCycles (N k : ℕ) (t : ZMod N) (d : ℕ) :
    Decidable (ProgCycles N k t d) := by
  rw [progCycles_def]
  infer_instance

/-- **Example in Section 4.1** (lines 453–455): in $\mathbb{Z}_8$, $(1, 3, 5)$ (base $1$, step $2$,
length $3$) does not cycle, whereas $(5, 7, 1)$ (base $5$, step $2$, length $3$) does cycle. -/
theorem example_progCycles_eight :
    ¬ ProgCycles 8 3 1 2 ∧ ProgCycles 8 3 5 2 := by
  decide

/-! ### 2. Block Characterization of `constructedF m k` -/

/-- For $t \in \{1, \ldots, m\}$, `blockMaxDivisor m k t` is the largest element $g \in D(mk, k)$
satisfying $g \le t$. -/
noncomputable def blockMaxDivisor (m k t : ℕ) : ℕ :=
  ((commonDiffGcdSet (m * k) k).filter (· ≤ t)).sup id

theorem blockMaxDivisor_def (m k t : ℕ) :
    blockMaxDivisor m k t = ((commonDiffGcdSet (m * k) k).filter (· ≤ t)).sup id := by rfl

/-- When $m > 0$, $k \ge 3$, and $1 \le t$, `blockMaxDivisor m k t` belongs to $D(mk, k)$ and
satisfies $1 \le \mathrm{blockMaxDivisor}(m, k, t) \le \min(t, m)$ and
$\mathrm{blockMaxDivisor}(m, k, t) \mid k$. -/
theorem blockMaxDivisor_mem_and_le {m k t : ℕ} (hm : 0 < m) (hk : 3 ≤ k) (ht1 : 1 ≤ t) :
    blockMaxDivisor m k t ∈ commonDiffGcdSet (m * k) k ∧
    1 ≤ blockMaxDivisor m k t ∧
    blockMaxDivisor m k t ≤ t ∧
    blockMaxDivisor m k t ≤ m ∧
    blockMaxDivisor m k t ∣ k := by
  let S := (commonDiffGcdSet (m * k) k).filter (· ≤ t)
  have h1_S : 1 ∈ S := Finset.mem_filter.mpr ⟨one_mem_commonDiffGcdSet_mul hm hk, ht1⟩
  have hS_ne : S.Nonempty := ⟨1, h1_S⟩
  have hsup_eq : blockMaxDivisor m k t = S.max' hS_ne := by
    rw [blockMaxDivisor_def]
    apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro g hg
      exact Finset.le_max' S g hg
    · exact Finset.le_sup (f := id) (Finset.max'_mem S hS_ne)
  have hmem_S : blockMaxDivisor m k t ∈ S := hsup_eq ▸ Finset.max'_mem S hS_ne
  rcases Finset.mem_filter.mp hmem_S with ⟨hmem_D, hle_t⟩
  rcases (mem_commonDiffGcdSet_mul_iff hm hk).mp hmem_D with ⟨hge1, hle_m, hdvd_k⟩
  exact ⟨hmem_D, hge1, hle_t, hle_m, hdvd_k⟩

/-- If $g \in D(mk, k)$ and $g \le t$, then $g \le \mathrm{blockMaxDivisor}(m, k, t)$. -/
theorem le_blockMaxDivisor {m k t g : ℕ} (hg : g ∈ commonDiffGcdSet (m * k) k) (hgt : g ≤ t) :
    g ≤ blockMaxDivisor m k t := by
  rw [blockMaxDivisor_def]
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hg, hgt⟩)

/-- If $1 \le t < k$ ($m > 0, k \ge 3$), then `blockMaxDivisor m k t` is a proper divisor of $k$,
so $2 \cdot \mathrm{blockMaxDivisor}(m, k, t) \le k$ and
$\mathrm{blockMaxDivisor}(m, k, t) \le k / 2$. -/
theorem two_mul_blockMaxDivisor_le_of_lt {m k t : ℕ} (hm : 0 < m) (hk : 3 ≤ k) (ht1 : 1 ≤ t)
    (htk : t < k) :
    2 * blockMaxDivisor m k t ≤ k ∧ blockMaxDivisor m k t ≤ k / 2 := by
  obtain ⟨_, hg1, hgt, _, hgdvd⟩ := blockMaxDivisor_mem_and_le hm hk ht1
  obtain ⟨q, hq⟩ := hgdvd
  have hq2 : 2 ≤ q := by
    by_contra hlt2
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl
    · simp at hq; omega
    · simp at hq; omega
  have h2 : 2 * blockMaxDivisor m k t ≤ k := by
    calc 2 * blockMaxDivisor m k t = blockMaxDivisor m k t * 2 := mul_comm _ _
      _ ≤ blockMaxDivisor m k t * q := Nat.mul_le_mul_left _ hq2
      _ = k := hq.symm
  exact ⟨h2, by omega⟩

/-- In the $t$-th block ($1 \le t \le m$, $1 \le \alpha \le k$), the element
`((t * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k))` belongs to `constructedF m k` if and only if
$\alpha \le \mathrm{blockMaxDivisor}(m, k, t)$. -/
theorem mul_sub_natCast_mem_constructedF_iff {m k t α : ℕ} (hm : 0 < m) (hk : 3 ≤ k)
    (ht1 : 1 ≤ t) (htm : t ≤ m) (hα1 : 1 ≤ α) (hαk : α ≤ k) :
    ((t * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k)) ∈ constructedF m k ↔
      α ≤ blockMaxDivisor m k t := by
  refine ⟨?_, ?_⟩
  · intro hx
    rw [constructedF_def, Finset.mem_biUnion] at hx
    rcases hx with ⟨d, hd_D, hx_comp⟩
    rcases (mem_commonDiffGcdSet_mul_iff hm hk).mp hd_D with ⟨hd1, hdm, hddvd⟩
    have hdk : d ≤ k := Nat.le_of_dvd (by omega) hddvd
    rw [constructedFComponent_def, mem_constructedFSlice_iff] at hx_comp
    rcases hx_comp with ⟨α', hα'_lo, hα'_hi, hx_row⟩
    rcases mem_constructedFRow_iff.mp hx_row with ⟨t', ht'_lo, ht'_hi, heq⟩
    have hinj := (mul_sub_natCast_inj (hd1.trans ht'_lo) ht'_hi (by omega) (hα'_hi.trans hdk)
      ht1 htm hα1 hαk).mp heq
    rcases hinj with ⟨rfl, rfl⟩
    exact hα'_hi.trans (le_blockMaxDivisor hd_D ht'_lo)
  · intro hα_le
    have hmem_D := (blockMaxDivisor_mem_and_le hm hk ht1).1
    have hle_t := (blockMaxDivisor_mem_and_le hm hk ht1).2.2.1
    apply constructedFRow_subset_constructedF hmem_D hα1 hα_le
    exact mem_constructedFRow_iff.mpr ⟨t, hle_t, htm, rfl⟩

/-- Characterization of membership in `constructedF m k` via quotient and remainder of `x.val`
modulo $k$: for $m > 0, k \ge 3$ and $x \in \mathbb{Z}_{mk}$, $x \in \mathrm{constructedF}(m, k)$
if and only if
$k - \mathrm{blockMaxDivisor}(m, k, x.\mathrm{val} / k + 1) \le x.\mathrm{val} \bmod k$. -/
theorem mem_constructedF_iff_val_mod {m k : ℕ} (hm : 0 < m) (hk : 3 ≤ k) (x : ZMod (m * k)) :
    x ∈ constructedF m k ↔
      k - blockMaxDivisor m k (x.val / k + 1) ≤ x.val % k := by
  have hk0 : 0 < k := by omega
  have : NeZero (m * k) := ⟨(Nat.mul_pos hm hk0).ne'⟩
  set q := x.val / k
  set t := q + 1
  set r := x.val % k
  set α := k - r
  have hr_lt : r < k := Nat.mod_lt x.val hk0
  have ht1 : 1 ≤ t := Nat.le_add_left 1 q
  have htm : t ≤ m := by
    have hlt : q < m := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using x.val_lt)
    omega
  have hα1 : 1 ≤ α := by omega
  have hαk : α ≤ k := by omega
  have hx_eq : ((t * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k)) = x := by
    have hval := (val_mul_sub_natCast ht1 htm hα1 hαk).1
    apply ZMod.val_injective
    rw [hval]
    have hdiv_mod : k * q + r = x.val := Nat.div_add_mod x.val k
    have htk : t * k = k * q + k := by
      dsimp [t]
      ring
    omega
  rw [← hx_eq, mul_sub_natCast_mem_constructedF_iff hm hk ht1 htm hα1 hαk]
  have hgb_le : blockMaxDivisor m k t ≤ k :=
    Nat.le_of_dvd hk0 (blockMaxDivisor_mem_and_le hm hk ht1).2.2.2.2
  omega

/-- Every element $x \in \mathrm{constructedF}(m, k)$ ($m > 0, k \ge 3$) satisfies
$k - 1 \le x.\mathrm{val} \le mk - 1$. -/
theorem val_ge_sub_one_of_mem_constructedF {m k : ℕ} (hm : 0 < m) (hk : 3 ≤ k)
    {x : ZMod (m * k)} (hx : x ∈ constructedF m k) :
    k - 1 ≤ x.val := by
  have hmod := (mem_constructedF_iff_val_mod hm hk x).mp hx
  rcases Nat.eq_zero_or_pos (x.val / k) with hdiv0 | hdiv_pos
  · have hb1 : blockMaxDivisor m k 1 = 1 := by
      obtain ⟨_, hge1, hle1, _, _⟩ := blockMaxDivisor_mem_and_le hm hk le_rfl
      omega
    rw [hdiv0, zero_add, hb1] at hmod
    have := Nat.mod_le x.val k
    omega
  · have hdiv_mod : k * (x.val / k) + x.val % k = x.val := Nat.div_add_mod x.val k
    have : k ≤ k * (x.val / k) := Nat.le_mul_of_pos_right k hdiv_pos
    omega

/-! ### 3. Proposition 4.1: $\chi(mk, k) = 2$ for $k > m$ -/

/-- When $0 < m < k$ ($k \ge 3$), every element $x \in \mathrm{constructedF}(m, k)$ has
$k - k / 2 \le x.\mathrm{val} \bmod k$. -/
theorem val_mod_ge_of_mem_constructedF_of_lt {m k : ℕ} (hm : 0 < m) (hk : 3 ≤ k) (hmk : m < k)
    {x : ZMod (m * k)} (hx : x ∈ constructedF m k) :
    k - k / 2 ≤ x.val % k := by
  have hk0 : 0 < k := by omega
  have : NeZero (m * k) := ⟨(Nat.mul_pos hm hk0).ne'⟩
  have hmod := (mem_constructedF_iff_val_mod hm hk x).mp hx
  set q := x.val / k
  have hlt_m : q < m := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using x.val_lt)
  have htk : q + 1 < k := by omega
  have hle_half := (two_mul_blockMaxDivisor_le_of_lt hm hk (Nat.le_add_left 1 q) htk).2
  omega

/-- For any $k$-term cyclic arithmetic progression $A = \mathrm{cyclicArithProgSet}(mk, k, a, d)$
($m > 0, k \ge 3$) with $g = \gcd(d, k)$ and any residue $r \in \{0, \ldots, k - 1\}$ satisfying
$r \equiv a.\mathrm{val} \pmod g$, there are at least $g$ distinct elements $x \in A$ with
$x.\mathrm{val} \bmod k = r$. -/
theorem le_card_filter_val_mod_eq_of_isCyclicArithProgWithDiff {m k d r : ℕ}
    {A : Finset (ZMod (m * k))} (hm : 0 < m) (hk : 3 ≤ k)
    (hA : IsCyclicArithProgWithDiff (m * k) k A d) (hr_lt : r < k) :
    ∃ r₀ < Nat.gcd d k,
      Nat.gcd d k ≤ #(A.filter (fun x ↦ x.val % k = r₀)) ∧
      (Nat.gcd d k = 1 → 1 ≤ #(A.filter (fun x ↦ x.val % k = r))) := by
  have hk0 : 0 < k := by omega
  have : NeZero (m * k) := ⟨(Nat.mul_pos hm hk0).ne'⟩
  rcases isCyclicArithProgWithDiff_iff.mp hA with ⟨hd0, hdN, hcard, a, rfl⟩
  set g := Nat.gcd d k
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left k hd0
  have hgk : g ∣ k := Nat.gcd_dvd_right d k
  have hgd : g ∣ d := Nat.gcd_dvd_left d k
  set t := k / g
  have ht_mul : g * t = k := Nat.mul_div_cancel' hgk
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0, mul_zero] at ht_mul; omega
    · exact hpos
  set d₁ := d / g
  have hd_mul : g * d₁ = d := Nat.mul_div_cancel' hgd
  have hcop : Nat.Coprime d₁ t := by
    have h1 : Nat.gcd (g * d₁) (g * t) = g * Nat.gcd d₁ t := Nat.gcd_mul_left g d₁ t
    rw [hd_mul, ht_mul] at h1
    have h2 : g * Nat.gcd d₁ t = g * 1 := by linarith
    exact Nat.eq_of_mul_eq_mul_left hg1 h2
  have hnd : ZMod.IsNondegArithProg k a (d : ZMod (m * k)) :=
    (card_cyclicArithProgSet_eq_iff (m * k) k a d).mp hcard
  -- Helper: for any target `r' < k` with `a.val % g = r' % g`, there are `g` elements with
  -- `x.val % k = r'`.
  have hsolve : ∀ r' < k, a.val % g = r' % g →
      g ≤ #((cyclicArithProgSet (m * k) k a d).filter (fun x ↦ x.val % k = r')) := by
    intro r' hr'_lt hmod_eq
    set α := k - r'
    have hα1 : 1 ≤ α := by omega
    have hαk : α ≤ k := by omega
    have hg_dvd_aα : g ∣ a.val + α := by
      obtain ⟨qk, hqk⟩ := hgk
      have hdiv_a : g * (a.val / g) + a.val % g = a.val := Nat.div_add_mod a.val g
      have hdiv_r : g * (r' / g) + r' % g = r' := Nat.div_add_mod r' g
      have hr'_le : g * (r' / g) ≤ g * qk := by omega
      have hq_le : r' / g ≤ qk := Nat.le_of_mul_le_mul_left hr'_le hg1
      refine ⟨a.val / g + qk - r' / g, ?_⟩
      have hmul : g * (a.val / g + qk - r' / g) =
          g * (a.val / g) + g * qk - g * (r' / g) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_add]
      omega
    obtain ⟨q, hq⟩ := hg_dvd_aα
    have : NeZero t := ⟨ht0.ne'⟩
    let u : (ZMod t)ˣ := ZMod.unitOfCoprime d₁ hcop
    let z : ZMod t := -(q : ZMod t) * ↑u⁻¹
    have ht_dvd : t ∣ q + z.val * d₁ := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hu : (↑u : ZMod t) = (d₁ : ZMod t) := ZMod.coe_unitOfCoprime d₁ hcop
      push_cast
      rw [ZMod.natCast_zmod_val, ← hu]
      simp [z, mul_assoc]
    let idx : Fin g → Fin k := fun v ↦
      ⟨z.val + v.1 * t, by
        calc z.val + v.1 * t < t + v.1 * t := Nat.add_lt_add_right z.val_lt (v.1 * t)
          _ = (v.1 + 1) * t := by ring
          _ ≤ g * t := Nat.mul_le_mul_right t v.2
          _ = k := ht_mul⟩
    have hidx_inj : Function.Injective idx := by
      intro v₁ v₂ heq
      have hval := congrArg Fin.val heq
      dsimp [idx] at hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right ht0 (by omega))
    let f : Fin g → ZMod (m * k) := fun v ↦ a + ((idx v).1 : ℕ) • (d : ZMod (m * k))
    have hf_inj : Function.Injective f := (ZMod.isNondegArithProg_iff.mp hnd).comp hidx_inj
    have hf_mem : ∀ v : Fin g,
        f v ∈ (cyclicArithProgSet (m * k) k a d).filter (fun x ↦ x.val % k = r') := by
      intro v
      rw [Finset.mem_filter]
      refine ⟨mem_cyclicArithProgSet_iff.mpr ⟨idx v, rfl⟩, ?_⟩
      have hcast : f v = ((a.val + (z.val + v.1 * t) * d : ℕ) : ZMod (m * k)) := by
        dsimp [f, idx]
        conv_lhs => rw [← ZMod.natCast_zmod_val a, nsmul_eq_mul]
        push_cast
        rfl
      have hval_mod : (f v).val % k = (a.val + (z.val + v.1 * t) * d) % k := by
        rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_left k m)]
      have hdiv : k ∣ a.val + (z.val + v.1 * t) * d + α := by
        have h1 : a.val + (z.val + v.1 * t) * d + α =
            g * (q + z.val * d₁) + v.1 * ((g * t) * d₁) := by
          calc a.val + (z.val + v.1 * t) * d + α
              = (a.val + α) + z.val * d + v.1 * t * d := by ring
            _ = g * q + z.val * (g * d₁) + v.1 * t * (g * d₁) := by rw [hq, hd_mul]
            _ = g * (q + z.val * d₁) + v.1 * ((g * t) * d₁) := by ring
        rw [h1, ht_mul]
        refine dvd_add ?_ ⟨v.1 * d₁, by ring⟩
        rw [← ht_mul]
        exact mul_dvd_mul_left g ht_dvd
      obtain ⟨s, hs⟩ := hdiv
      have hs1 : 1 ≤ s := by
        by_contra h0
        have : s = 0 := by omega
        rw [this, mul_zero] at hs
        omega
      have heq_s : a.val + (z.val + v.1 * t) * d = r' + (s - 1) * k := by
        have : k * s = (s - 1) * k + k := by
          calc k * s = (s - 1 + 1) * k := by rw [Nat.sub_add_cancel hs1, mul_comm]
            _ = (s - 1) * k + k := by ring
        omega
      rw [hval_mod, heq_s, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr'_lt]
    calc g = #(Finset.univ : Finset (Fin g)) := (Finset.card_fin g).symm
      _ = #(Finset.univ.image f) := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ #((cyclicArithProgSet (m * k) k a d).filter (fun x ↦ x.val % k = r')) := by
        apply Finset.card_le_card
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
        exact hf_mem v
  have hr₀_lt : a.val % g < g := Nat.mod_lt a.val hg1
  have hr₀_k : a.val % g < k := lt_of_lt_of_le hr₀_lt (Nat.le_of_dvd hk0 hgk)
  refine ⟨a.val % g, hr₀_lt, hsolve (a.val % g) hr₀_k (Nat.mod_eq_of_lt hr₀_lt).symm, ?_⟩
  intro hg_eq1
  have h1 := hsolve r hr_lt (by rw [hg_eq1, Nat.mod_one, Nat.mod_one])
  omega

/-- **Key lemma for Proposition 4.1**: when $0 < m < k$ ($k \ge 3$), `constructedF m k` contains no
$k$-term cyclic arithmetic progressions mod $mk$. -/
theorem isAPFree_constructedF_of_lt {m k : ℕ} (hm : 0 < m) (hk : 3 ≤ k) (hmk : m < k) :
    IsAPFree (m * k) k (constructedF m k) := by
  rw [isAPFree_iff]
  intro A hA hsub
  rcases isCyclicArithProg_iff.mp hA with ⟨d, hdA⟩
  set g := Nat.gcd d k
  have hg_D : g ∈ commonDiffGcdSet (m * k) k :=
    mem_commonDiffGcdSet_iff.mpr ⟨d, ⟨A, hdA⟩, rfl⟩
  rcases (mem_commonDiffGcdSet_mul_iff hm hk).mp hg_D with ⟨hg1, hgm, hgdvd⟩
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
    le_card_filter_val_mod_eq_of_isCyclicArithProgWithDiff hm hk hdA (r := 0) (by omega)
  have hne : (A.filter (fun x ↦ x.val % k = r₀)).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le hg1 hcard_r₀)
  obtain ⟨x, hx⟩ := hne
  rcases Finset.mem_filter.mp hx with ⟨hxA, hx_mod⟩
  have hx_ge := val_mod_ge_of_mem_constructedF_of_lt hm hk hmk (hsub hxA)
  omega

/-- **Chromatic number for $k > m$ (`\label{prop:4.1new}`, Proposition 4.1)**: let
$m \in \mathbb{Z}^+$. If $k > m$ ($k \ge 3$), then $\chi(mk, k) = 2$. -/
theorem cyclicChromaticNum_mul_eq_two_of_lt {m k : ℕ} [NeZero (m * k)] (hm : 0 < m) (hk : 3 ≤ k)
    (hmk : m < k) : cyclicChromaticNum (m * k) k = 2 := by
  apply le_antisymm
  · let P : Fin 2 → Finset (ZMod (m * k)) :=
      fun i ↦ if i.1 = 0 then constructedB m k else constructedF m k
    apply cyclicChromaticNum_le_of_isAPFree_cover hk (by decide) P
    · intro x
      by_cases hxF : x ∈ constructedF m k
      · exact ⟨⟨1, by decide⟩, by simp [P, hxF]⟩
      · refine ⟨⟨0, by decide⟩, ?_⟩
        simp [P, constructedB_def, hxF]
    · intro i
      fin_cases i
      · simpa [P] using isAPFree_constructedB hm hk
      · simpa [P] using isAPFree_constructedF_of_lt hm hk hmk
  · exact two_le_cyclicChromaticNum hk (Nat.le_mul_of_pos_left k hm)

/-! ### 4. Section 4.1: Alternating Partition of $F$ and Lemma 4.2 -/

/-- The 0-based rank (position) of $x \in \mathbb{Z}_N$ in a finite subset $S \subseteq
\mathbb{Z}_N$ when the elements of $S$ are arranged in increasing order of their integer
representatives `y.val`. -/
def rankInFinset {N : ℕ} (S : Finset (ZMod N)) (x : ZMod N) : ℕ :=
  #(S.filter (fun y ↦ y.val < x.val))

theorem rankInFinset_def {N : ℕ} (S : Finset (ZMod N)) (x : ZMod N) :
    rankInFinset S x = #(S.filter (fun y ↦ y.val < x.val)) := by rfl

/-- The first alternating subset $F'$ of Lemma 4.2, consisting of elements of
$S$ whose 0-based rank in $S$ has even quotient when divided by $\lfloor k / 2 \rfloor$. -/
def altPartFirst {N : ℕ} (S : Finset (ZMod N)) (k : ℕ) : Finset (ZMod N) :=
  S.filter (fun x ↦ (rankInFinset S x / (k / 2)) % 2 = 0)

theorem altPartFirst_def {N : ℕ} (S : Finset (ZMod N)) (k : ℕ) :
    altPartFirst S k = S.filter (fun x ↦ (rankInFinset S x / (k / 2)) % 2 = 0) := by rfl

/-- The second alternating subset $F''$ of Lemma 4.2, consisting of elements
of $S$ whose 0-based rank in $S$ has odd quotient when divided by $\lfloor k / 2 \rfloor$. -/
def altPartSecond {N : ℕ} (S : Finset (ZMod N)) (k : ℕ) : Finset (ZMod N) :=
  S.filter (fun x ↦ (rankInFinset S x / (k / 2)) % 2 = 1)

theorem altPartSecond_def {N : ℕ} (S : Finset (ZMod N)) (k : ℕ) :
    altPartSecond S k = S.filter (fun x ↦ (rankInFinset S x / (k / 2)) % 2 = 1) := by rfl

/-- `altPartFirst S k` and `altPartSecond S k` partition `S`. -/
theorem altPartFirst_union_altPartSecond {N : ℕ} (S : Finset (ZMod N)) (k : ℕ) :
    altPartFirst S k ∪ altPartSecond S k = S ∧
    Disjoint (altPartFirst S k) (altPartSecond S k) := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [altPartFirst_def, altPartSecond_def, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (rankInFinset S x / (k / 2)) with h0 | h1
    · exact Or.inl ⟨hx, h0⟩
    · exact Or.inr ⟨hx, h1⟩
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [altPartFirst_def, Finset.mem_filter] at hx₁
    rw [altPartSecond_def, Finset.mem_filter] at hx₂
    omega

/-- In block $s \in \{1, \ldots, m\}$, the number of elements of `constructedF m k` with quotient
`y.val / k = s - 1` is `blockMaxDivisor m k s`. -/
theorem card_filter_constructedF_div_eq {m k s : ℕ} (hm : 0 < m) (hk : 3 ≤ k) (hs1 : 1 ≤ s)
    (hsm : s ≤ m) :
    #((constructedF m k).filter (fun y ↦ y.val / k = s - 1)) = blockMaxDivisor m k s := by
  have hk0 : 0 < k := by omega
  have : NeZero (m * k) := ⟨(Nat.mul_pos hm hk0).ne'⟩
  have hgb_le : blockMaxDivisor m k s ≤ k :=
    Nat.le_of_dvd hk0 (blockMaxDivisor_mem_and_le hm hk hs1).2.2.2.2
  have heq :
      (constructedF m k).filter (fun y ↦ y.val / k = s - 1) =
        (Finset.Icc 1 (blockMaxDivisor m k s)).image
          (fun α : ℕ ↦ ((s * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k))) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨hyF, hy_div⟩
      have hmod := (mem_constructedF_iff_val_mod hm hk y).mp hyF
      have hs_eq : y.val / k + 1 = s := by omega
      rw [hs_eq] at hmod
      set α := k - y.val % k
      have hr_lt : y.val % k < k := Nat.mod_lt y.val hk0
      have hα1 : 1 ≤ α := by omega
      have hα_hi : α ≤ blockMaxDivisor m k s := by omega
      refine ⟨α, ⟨hα1, hα_hi⟩, ?_⟩
      have hval := (val_mul_sub_natCast hs1 hsm hα1 (hα_hi.trans hgb_le)).1
      apply ZMod.val_injective
      rw [hval]
      have hdiv_mod : k * (y.val / k) + y.val % k = y.val := Nat.div_add_mod y.val k
      have hsk : s * k = k * (y.val / k) + k := by
        rw [← hs_eq]
        ring
      omega
    · rintro ⟨α, ⟨hα1, hα_hi⟩, rfl⟩
      have hαk : α ≤ k := hα_hi.trans hgb_le
      refine ⟨(mul_sub_natCast_mem_constructedF_iff hm hk hs1 hsm hα1 hαk).mpr hα_hi, ?_⟩
      exact (val_mul_sub_natCast hs1 hsm hα1 hαk).2.1
  rw [heq, Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro α₁ hα₁ α₂ hα₂ hEq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hα₁ hα₂
    exact ((mul_sub_natCast_inj hs1 hsm hα₁.1 (hα₁.2.trans hgb_le) hs1 hsm hα₂.1
      (hα₂.2.trans hgb_le)).mp hEq).2

/-- In block $t \in \{1, \ldots, m\}$, the number of elements of `constructedF m k` strictly below
$(t - 1)k$ (i.e. with `y.val / k < t - 1`) is
$\sum_{s=1}^{t-1} \mathrm{blockMaxDivisor}(m, k, s)$. -/
theorem card_filter_constructedF_div_lt {m k t : ℕ} (hm : 0 < m) (hk : 3 ≤ k) (ht1 : 1 ≤ t)
    (htm : t ≤ m) :
    #((constructedF m k).filter (fun y ↦ y.val / k < t - 1)) =
      ∑ s ∈ Finset.Icc 1 (t - 1), blockMaxDivisor m k s := by
  have hbi :
      (constructedF m k).filter (fun y ↦ y.val / k < t - 1) =
        (Finset.Icc 1 (t - 1)).biUnion
          (fun s ↦ (constructedF m k).filter (fun y ↦ y.val / k = s - 1)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    refine ⟨fun ⟨hyF, hlt⟩ ↦ ?_, ?_⟩
    · exact ⟨y.val / k + 1, ⟨Nat.le_add_left 1 (y.val / k), Nat.lt_iff_add_one_le.mp hlt⟩,
        hyF, (Nat.add_sub_cancel (y.val / k) 1).symm⟩
    · rintro ⟨s, ⟨hs1, hst⟩, hyF, hdiv⟩
      exact ⟨hyF, by omega⟩
  rw [hbi, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_Icc] at hs
    exact card_filter_constructedF_div_eq hm hk hs.1 (hs.2.trans (by omega))
  · intro s₁ hs₁ s₂ hs₂ hne
    simp only [Finset.mem_coe, Finset.mem_Icc] at hs₁ hs₂
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rw [Finset.mem_filter] at hy₁ hy₂
    omega

private lemma nat_lt_iff_div_lt_or_div_eq_and_mod_lt {a b k : ℕ} (hk : 0 < k) :
    a < b ↔ a / k < b / k ∨ (a / k = b / k ∧ a % k < b % k) := by
  set qa := a / k
  set qb := b / k
  set ra := a % k
  set rb := b % k
  have ha : k * qa + ra = a := Nat.div_add_mod a k
  have hb : k * qb + rb = b := Nat.div_add_mod b k
  have hra : ra < k := Nat.mod_lt a hk
  have hrb : rb < k := Nat.mod_lt b hk
  refine ⟨fun hlt ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_trichotomy qa qb with hqlt | hqeq | hqgt
    · exact Or.inl hqlt
    · have hk_eq : k * qa = k * qb := by rw [hqeq]
      exact Or.inr ⟨hqeq, by omega⟩
    · exfalso
      have : k * (qb + 1) ≤ k * qa := Nat.mul_le_mul_left k hqgt
      have : k * (qb + 1) = k * qb + k := by ring
      omega
  · rcases h with hqlt | ⟨hqeq, hrlt⟩
    · have : k * (qa + 1) ≤ k * qb := Nat.mul_le_mul_left k hqlt
      have : k * (qa + 1) = k * qa + k := by ring
      omega
    · have hk_eq : k * qa = k * qb := by rw [hqeq]
      omega

/-- Exact formula for `rankInFinset (constructedF m k)` on any element
$x = ((t \cdot k : \mathbb{N}) : \mathbb{Z}_{mk}) - (\alpha : \mathbb{Z}_{mk})$ ($1 \le t \le m$,
$1 \le \alpha \le \mathrm{blockMaxDivisor}(m, k, t)$):
$$\mathrm{rank}(t k - \alpha) = \sum_{s=1}^{t-1} g_s + (g_t - \alpha).$$ -/
theorem rankInFinset_constructedF_mul_sub {m k t α : ℕ} (hm : 0 < m) (hk : 3 ≤ k) (ht1 : 1 ≤ t)
    (htm : t ≤ m) (hα1 : 1 ≤ α) (hαg : α ≤ blockMaxDivisor m k t) :
    rankInFinset (constructedF m k) (((t * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k))) =
      (∑ s ∈ Finset.Icc 1 (t - 1), blockMaxDivisor m k s) + (blockMaxDivisor m k t - α) := by
  have hk0 : 0 < k := by omega
  have : NeZero (m * k) := ⟨(Nat.mul_pos hm hk0).ne'⟩
  have hgb_le : blockMaxDivisor m k t ≤ k :=
    Nat.le_of_dvd hk0 (blockMaxDivisor_mem_and_le hm hk ht1).2.2.2.2
  have hαk : α ≤ k := hαg.trans hgb_le
  set x : ZMod (m * k) := ((t * k : ℕ) : ZMod (m * k)) - (α : ZMod (m * k))
  have hx_props := val_mul_sub_natCast ht1 htm hα1 hαk
  let S₁ := (constructedF m k).filter (fun y ↦ y.val / k < t - 1)
  let S₂ := (constructedF m k).filter (fun y ↦ y.val / k = t - 1 ∧ y.val % k < k - α)
  have hunion :
      (constructedF m k).filter (fun y ↦ y.val < x.val) = S₁ ∪ S₂ := by
    ext y
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    rw [nat_lt_iff_div_lt_or_div_eq_and_mod_lt hk0, hx_props.2.1, hx_props.2.2, and_or_left]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [S₁, S₂, Finset.mem_filter] at hy₁ hy₂
    omega
  have hcard_S₂ : #S₂ = blockMaxDivisor m k t - α := by
    have heq :
        S₂ = (Finset.Icc (α + 1) (blockMaxDivisor m k t)).image
          (fun α' : ℕ ↦ ((t * k : ℕ) : ZMod (m * k)) - (α' : ZMod (m * k))) := by
      ext y
      simp only [S₂, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · rintro ⟨hyF, hy_div, hy_mod_lt⟩
        have hmod := (mem_constructedF_iff_val_mod hm hk y).mp hyF
        have ht_eq : y.val / k + 1 = t := by omega
        rw [ht_eq] at hmod
        set α' := k - y.val % k
        have hr_lt : y.val % k < k := Nat.mod_lt y.val hk0
        have hα'_lo : α + 1 ≤ α' := by omega
        have hα'_hi : α' ≤ blockMaxDivisor m k t := by omega
        refine ⟨α', ⟨hα'_lo, hα'_hi⟩, ?_⟩
        have hval := (val_mul_sub_natCast ht1 htm (by omega) (hα'_hi.trans hgb_le)).1
        apply ZMod.val_injective
        rw [hval]
        have hdiv_mod : k * (y.val / k) + y.val % k = y.val := Nat.div_add_mod y.val k
        have htk : t * k = k * (y.val / k) + k := by rw [← ht_eq]; ring
        omega
      · rintro ⟨α', ⟨hα'_lo, hα'_hi⟩, rfl⟩
        have hα'1 : 1 ≤ α' := by omega
        have hα'k : α' ≤ k := hα'_hi.trans hgb_le
        have hprops := val_mul_sub_natCast ht1 htm hα'1 hα'k
        refine ⟨(mul_sub_natCast_mem_constructedF_iff hm hk ht1 htm hα'1 hα'k).mpr hα'_hi,
          hprops.2.1, ?_⟩
        rw [hprops.2.2]
        omega
    rw [heq, Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro α₁ hα₁ α₂ hα₂ hEq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hα₁ hα₂
      exact ((mul_sub_natCast_inj ht1 htm (by omega) (hα₁.2.trans hgb_le) ht1 htm (by omega)
        (hα₂.2.trans hgb_le)).mp hEq).2
  rw [rankInFinset_def, hunion, Finset.card_union_of_disjoint hdisj,
    card_filter_constructedF_div_lt hm hk ht1 htm, hcard_S₂]

/-- The progression
$F_0 = \{k - 1, 2k - 1, \ldots, mk - 1\} \subseteq \mathrm{constructedF}(m, k)$. -/
def constructedFZero (m k : ℕ) : Finset (ZMod (m * k)) :=
  constructedFRow m k 1 1

theorem constructedFZero_def (m k : ℕ) :
    constructedFZero m k = constructedFRow m k 1 1 := by rfl

/-- For $m > 0$ and $k \ge 3$, $F_0 \subseteq \mathrm{constructedF}(m, k)$. -/
theorem constructedFZero_subset_constructedF {m k : ℕ} (hm : 0 < m) (hk : 3 ≤ k) :
    constructedFZero m k ⊆ constructedF m k :=
  constructedFRow_subset_constructedF (one_mem_commonDiffGcdSet_mul hm hk) le_rfl le_rfl

/-- **Alternating partition lemma (`\label{lem:partF}`, Lemma 4.2)**: let $m = k \ge 3$, and
partition $F = \mathrm{constructedF}(k, k)$ into $F' = \mathrm{altPartFirst}(F, k)$ and
$F'' = \mathrm{altPartSecond}(F, k)$. Then $F_0 = \{k - 1, 2k - 1, \ldots, k^2 - 1\}$ contains both
an element of $F'$ and an element of $F''$; consequently, neither $F'$ nor $F''$ contains all
elements of $F_0$. -/
theorem exists_mem_constructedFZero_altPartFirst_and_altPartSecond {k : ℕ} (hk : 3 ≤ k) :
    (∃ x ∈ constructedFZero k k, x ∈ altPartFirst (constructedF k k) k) ∧
    (∃ y ∈ constructedFZero k k, y ∈ altPartSecond (constructedF k k) k) := by
  have hk0 : 0 < k := by omega
  let R : ℕ → ℕ := fun t ↦ (∑ s ∈ Finset.Icc 1 t, blockMaxDivisor k k s) - 1
  have hrank_F0 : ∀ t : ℕ, 1 ≤ t → t ≤ k →
      rankInFinset (constructedF k k)
        (((t * k : ℕ) : ZMod (k * k)) - ((1 : ℕ) : ZMod (k * k))) = R t := by
    intro t ht1 htk
    have hg1 : 1 ≤ blockMaxDivisor k k t := (blockMaxDivisor_mem_and_le hk0 hk ht1).2.1
    rw [rankInFinset_constructedF_mul_sub hk0 hk ht1 htk le_rfl hg1]
    have hsplit : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : t ∉ Finset.Icc 1 (t - 1) := by simp; omega
    dsimp [R]
    rw [hsplit, Finset.sum_insert hnot]
    omega
  have hmem_F0 : ∀ t : ℕ, 1 ≤ t → t ≤ k →
      ((t * k : ℕ) : ZMod (k * k)) - ((1 : ℕ) : ZMod (k * k)) ∈ constructedFZero k k := by
    intro t ht1 htk
    rw [constructedFZero_def, mem_constructedFRow_iff]
    exact ⟨t, ht1, htk, rfl⟩
  have hR1 : R 1 = 0 := by
    have hb1 : blockMaxDivisor k k 1 = 1 := by
      obtain ⟨_, hge1, hle1, _, _⟩ := blockMaxDivisor_mem_and_le hk0 hk le_rfl
      omega
    dsimp [R]
    rw [Finset.Icc_self, Finset.sum_singleton, hb1]
  refine ⟨?_, ?_⟩
  · -- `t = 1` gives `k - 1 ∈ F₀` with rank `R 1 = 0`, so `(0 / (k / 2)) % 2 = 0`, hence in `F'`.
    let x₁ : ZMod (k * k) := ((1 * k : ℕ) : ZMod (k * k)) - ((1 : ℕ) : ZMod (k * k))
    have hx₁_F0 : x₁ ∈ constructedFZero k k := hmem_F0 1 le_rfl hk0
    refine ⟨x₁, hx₁_F0, ?_⟩
    rw [altPartFirst_def, Finset.mem_filter]
    refine ⟨constructedFZero_subset_constructedF hk0 hk hx₁_F0, ?_⟩
    rw [hrank_F0 1 le_rfl hk0, hR1, Nat.zero_div, Nat.zero_mod]
  · -- At `t = k - 1`, `R (k - 1) ≥ k - 2 ≥ k / 2`, while each step `R (t + 1) - R t ≤ k / 2`.
    have hRk1 : k / 2 ≤ R (k - 1) := by
      dsimp [R]
      have hge : ∑ _s ∈ Finset.Icc 1 (k - 1), 1 ≤
          ∑ s ∈ Finset.Icc 1 (k - 1), blockMaxDivisor k k s := by
        apply Finset.sum_le_sum
        intro s hs
        rw [Finset.mem_Icc] at hs
        exact (blockMaxDivisor_mem_and_le hk0 hk hs.1).2.1
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one] at hge
      omega
    have hex_t : ∃ t : ℕ, 1 ≤ t ∧ t ≤ k - 1 ∧ k / 2 ≤ R t ∧ R t < 2 * (k / 2) := by
      -- Inductively find the first `t ∈ [1, k - 1]` with `k / 2 ≤ R t`.
      suffices ∀ n : ℕ, 1 ≤ n → n ≤ k - 1 → k / 2 ≤ R n →
          ∃ t : ℕ, 1 ≤ t ∧ t ≤ n ∧ k / 2 ≤ R t ∧ R t < 2 * (k / 2) by
        obtain ⟨t, ht1, htn, hlo, hhi⟩ := this (k - 1) (by omega) le_rfl hRk1
        exact ⟨t, ht1, htn, hlo, hhi⟩
      intro n
      induction n with
      | zero => intro h1; omega
      | succ n ih =>
        intro hn1 hnk hRn
        rcases eq_or_lt_of_le hn1 with heq | hgt
        · have hn0 : n = 0 := by omega
          subst hn0
          rw [hR1] at hRn
          omega
        · by_cases hprev : k / 2 ≤ R n
          · obtain ⟨t, ht1, htn, hlo, hhi⟩ := ih (by omega) (by omega) hprev
            exact ⟨t, ht1, by omega, hlo, hhi⟩
          · refine ⟨n + 1, by omega, le_rfl, hRn, ?_⟩
            have hstep : R (n + 1) = R n + blockMaxDivisor k k (n + 1) := by
              dsimp [R]
              have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
                ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
              have hpos : 1 ≤ ∑ s ∈ Finset.Icc 1 n, blockMaxDivisor k k s := by
                have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
                exact le_trans (blockMaxDivisor_mem_and_le hk0 hk le_rfl).2.1
                  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h1_mem)
              rw [hsplit, Finset.sum_insert hnot]
              omega
            have hle_half : blockMaxDivisor k k (n + 1) ≤ k / 2 :=
              (two_mul_blockMaxDivisor_le_of_lt hk0 hk (by omega) (by omega)).2
            omega
    obtain ⟨t, ht1, htk1, hlo, hhi⟩ := hex_t
    have htk : t ≤ k := by omega
    let y : ZMod (k * k) := ((t * k : ℕ) : ZMod (k * k)) - ((1 : ℕ) : ZMod (k * k))
    have hy_F0 : y ∈ constructedFZero k k := hmem_F0 t ht1 htk
    refine ⟨y, hy_F0, ?_⟩
    rw [altPartSecond_def, Finset.mem_filter]
    refine ⟨constructedFZero_subset_constructedF hk0 hk hy_F0, ?_⟩
    rw [hrank_F0 t ht1 htk]
    have hdiv1 : R t / (k / 2) = 1 := by
      apply le_antisymm
      · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    rw [hdiv1]

/-- **First part of Lemma 4.2**: for $k \ge 3$, $F'$ does not contain all
elements of $F_0 = \{k - 1, 2k - 1, \ldots, k^2 - 1\}$. -/
theorem not_constructedFZero_subset_altPartFirst {k : ℕ} (hk : 3 ≤ k) :
    ¬ constructedFZero k k ⊆ altPartFirst (constructedF k k) k := by
  intro hsub
  obtain ⟨y, hyF0, hyF''⟩ := (exists_mem_constructedFZero_altPartFirst_and_altPartSecond hk).2
  have hyF' := hsub hyF0
  exact Finset.disjoint_left.mp (altPartFirst_union_altPartSecond (constructedF k k) k).2
    hyF' hyF''

/-- **Second part of Lemma 4.2**: for $k \ge 3$, $F''$ does not contain all
elements of $F_0 = \{k - 1, 2k - 1, \ldots, k^2 - 1\}$. -/
theorem not_constructedFZero_subset_altPartSecond {k : ℕ} (hk : 3 ≤ k) :
    ¬ constructedFZero k k ⊆ altPartSecond (constructedF k k) k := by
  intro hsub
  obtain ⟨x, hxF0, hxF'⟩ := (exists_mem_constructedFZero_altPartFirst_and_altPartSecond hk).1
  have hxF'' := hsub hxF0
  exact Finset.disjoint_left.mp (altPartFirst_union_altPartSecond (constructedF k k) k).2
    hxF' hxF''

end Papers.arxiv_2509_07926

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hue T. Nguyen, Tan D. Tran, Nguyen Long
   Giang, Canh V. Pham, "Fast Stochastic Greedy Algorithm for $k$-Submodular Cover Problem",
   arXiv:2511.00869v1, https://arxiv.org/abs/2511.00869v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00869.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Structural Properties of $k$-Submodular Functions and Applications

This module formalizes the structural $k$-submodular properties used throughout
`arXiv:2511.00869v1`:

- Ward–Živný fundamental implications (`main.tex:280–289`): every $k$-submodular function is
  orthant submodular (`IsKSubmodular.isOrthantSubmodular`) and pairwise monotone
  (`IsKSubmodular.isPairwiseMonotone`);
- telescoping marginal-gain upper bound (`IsOrthantSubmodular.sub_le_sum_marginalGain` and
  `IsKSubmodular.overwrite_sub_le_sum_marginalGain`, used in `main.tex:420`);
- upper truncation (`main.tex:307, 319`): `x ↦ min (f x) c` preserves monotonicity and
  $k$-submodularity (`IsMonotoneK.min_const`, `IsKSubmodular.min_const`);
- separable coordinatewise sums of monotone submodular set functions (bridging
  `Cslib.Algorithms.Lean.Submodular.IsSubmodular`);
- modular support-sum functions (`modularSupportFn`) and the extended $k$-type Product Revenue
  objective (`revenueFn`, Section 4, `main.tex:493–498`), proving monotonicity and
  $k$-submodularity of both.

## Main results

- `Papers.arxiv_2511_00869.IsKSubmodular.isOrthantSubmodular`
- `Papers.arxiv_2511_00869.IsKSubmodular.isPairwiseMonotone`
- `Papers.arxiv_2511_00869.IsKSubmodular.min_const`
- `Papers.arxiv_2511_00869.isKSubmodular_revenueFn`
-/

public section

namespace Papers.arxiv_2511_00869

/-! ## Ward–Živný Implications (`main.tex:280–289`) -/

section WardZivny

variable {V : Type*} {k : ℕ}

private theorem kInf_addElem_of_le [DecidableEq V] {x y : KSet V k} (hxy : x ≤ y)
    {e : V} (hy : y.pos e = none) (i : Fin k) :
    KSet.kInf (x.addElem e i) y = x := by
  apply KSet.ext
  funext u
  rw [KSet.kInf_pos]
  by_cases hue : u = e
  · subst hue
    have hxe : x.pos u = none := by
      cases hx : x.pos u with
      | none => rfl
      | some j =>
        have h := hxy u j hx
        rw [hy] at h
        exact absurd h (by simp)
    rw [KSet.addElem_pos_self, hy, hxe]
    simp
  · rw [KSet.addElem_pos_of_ne _ hue]
    cases hx : x.pos u with
    | none =>
      by_cases h : (none : Option (Fin k)) = y.pos u <;> simp [h]
    | some j =>
      have hyj : y.pos u = some j := hxy u j hx
      simp [hyj]

private theorem kSup_addElem_of_le [DecidableEq V] {x y : KSet V k} (hxy : x ≤ y)
    {e : V} (hy : y.pos e = none) (i : Fin k) :
    KSet.kSup (x.addElem e i) y = y.addElem e i := by
  apply KSet.ext
  funext u
  rw [KSet.kSup_pos]
  by_cases hue : u = e
  · subst hue
    rw [KSet.addElem_pos_self, KSet.addElem_pos_self, hy]
  · rw [KSet.addElem_pos_of_ne _ hue, KSet.addElem_pos_of_ne _ hue]
    cases hx : x.pos u with
    | none => rfl
    | some j =>
      have hyj : y.pos u = some j := hxy u j hx
      simp [hyj]

private theorem kInf_addElem_addElem [DecidableEq V] {x : KSet V k} {e : V}
    (hx : x.pos e = none) {i j : Fin k} (hij : i ≠ j) :
    KSet.kInf (x.addElem e i) (x.addElem e j) = x := by
  apply KSet.ext
  funext u
  rw [KSet.kInf_pos]
  by_cases hue : u = e
  · subst hue
    rw [KSet.addElem_pos_self, KSet.addElem_pos_self, hx]
    simp [hij]
  · rw [KSet.addElem_pos_of_ne _ hue, KSet.addElem_pos_of_ne _ hue]
    simp

private theorem kSup_addElem_addElem [DecidableEq V] {x : KSet V k} {e : V}
    (hx : x.pos e = none) {i j : Fin k} (hij : i ≠ j) :
    KSet.kSup (x.addElem e i) (x.addElem e j) = x := by
  apply KSet.ext
  funext u
  rw [KSet.kSup_pos]
  by_cases hue : u = e
  · subst hue
    rw [KSet.addElem_pos_self, KSet.addElem_pos_self, hx]
    simp [hij]
  · rw [KSet.addElem_pos_of_ne _ hue, KSet.addElem_pos_of_ne _ hue]
    cases x.pos u <;> simp

/-- Every $k$-submodular function is orthant submodular (`main.tex:280–285`). -/
theorem IsKSubmodular.isOrthantSubmodular [DecidableEq V] {f : KSet V k → ℝ}
    (hf : IsKSubmodular f) : IsOrthantSubmodular f := by
  rw [isOrthantSubmodular_iff]
  intro x y hxy e hy i
  have h := (isKSubmodular_iff f).mp hf (x.addElem e i) y
  rw [kInf_addElem_of_le hxy hy i, kSup_addElem_of_le hxy hy i] at h
  rw [marginalGain_eq, marginalGain_eq]
  linarith

/-- Every $k$-submodular function satisfies pairwise monotonicity (`main.tex:280, 286–289`). -/
theorem IsKSubmodular.isPairwiseMonotone [DecidableEq V] {f : KSet V k → ℝ}
    (hf : IsKSubmodular f) : IsPairwiseMonotone f := by
  rw [isPairwiseMonotone_iff]
  intro x e hx i j hij
  have h := (isKSubmodular_iff f).mp hf (x.addElem e i) (x.addElem e j)
  rw [kInf_addElem_addElem hx hij, kSup_addElem_addElem hx hij] at h
  rw [marginalGain_eq, marginalGain_eq]
  linarith

end WardZivny

/-! ## Telescoping Marginal-Gain Subadditivity -/

section Telescoping

variable {V : Type*} {k : ℕ}

/-- Marginal gain of adding element `e` at its position in `y` (or `0` if `e ∉ supp y`). -/
def marginalGainAt [DecidableEq V] (f : KSet V k → ℝ) (x y : KSet V k) (e : V) : ℝ :=
  match y.pos e with
  | some i => marginalGain f x e i
  | none => 0

theorem marginalGainAt_eq_of_pos [DecidableEq V] (f : KSet V k → ℝ) (x y : KSet V k) {e : V}
    {i : Fin k} (hy : y.pos e = some i) : marginalGainAt f x y e = marginalGain f x e i := by
  simp [marginalGainAt, hy]

theorem marginalGainAt_nonneg [DecidableEq V] {f : KSet V k → ℝ} (hmono : IsMonotoneK f)
    {x y : KSet V k} {e : V} (hx : x.pos e = none) :
    0 ≤ marginalGainAt f x y e := by
  simp only [marginalGainAt]
  cases y.pos e with
  | none => exact le_rfl
  | some i => exact (isMonotoneK_iff_marginalGain f).mp hmono x e hx i

/-- Telescoping subadditivity for orthant submodular functions: whenever $\mathbf{x} \sqsubseteq
\mathbf{y}$, $f(\mathbf{y}) - f(\mathbf{x}) \le \sum_{e \in \mathrm{supp}(\mathbf{y}) \setminus
\mathrm{supp}(\mathbf{x})} \Delta_{(e, \mathbf{y}(e))} f(\mathbf{x})$. -/
theorem IsOrthantSubmodular.sub_le_sum_marginalGain [Fintype V] [DecidableEq V]
    {f : KSet V k → ℝ} (horth : IsOrthantSubmodular f) {x y : KSet V k} (hxy : x ≤ y) :
    f y - f x ≤ ∑ e ∈ y.supp \ x.supp, marginalGainAt f x y e := by
  suffices ∀ n : ℕ, ∀ x y : KSet V k, x ≤ y → (y.supp \ x.supp).card = n →
      f y - f x ≤ ∑ e ∈ y.supp \ x.supp, marginalGainAt f x y e from
    this (y.supp \ x.supp).card x y hxy rfl
  intro n
  induction n with
  | zero =>
    intro x y hxy hcard
    have hsub : y.supp ⊆ x.supp :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
    have heq : x = y := by
      apply le_antisymm hxy
      intro e i hyi
      have hmem : e ∈ x.supp := hsub (KSet.mem_supp_iff_exists.mpr ⟨i, hyi⟩)
      rcases KSet.mem_supp_iff_exists.mp hmem with ⟨j, hxj⟩
      have hjeq := Option.some.inj ((hxy e j hxj).symm.trans hyi)
      rwa [← hjeq]
    subst heq
    simp
  | succ m ih =>
    intro x y hxy hcard
    obtain ⟨e, he⟩ : (y.supp \ x.supp).Nonempty := Finset.card_pos.mp (by omega)
    have he_mem : e ∈ y.supp ∧ e ∉ x.supp := Finset.mem_sdiff.mp he
    rcases KSet.mem_supp_iff_exists.mp he_mem.1 with ⟨i, hyi⟩
    have hxe : x.pos e = none := KSet.notMem_supp_iff.mp he_mem.2
    let x' : KSet V k := x.addElem e i
    have hxx' : x ≤ x' := KSet.le_addElem hxe i
    have hx'y : x' ≤ y := by
      intro u j hu
      by_cases hue : u = e
      · subst hue
        rw [KSet.addElem_pos_self] at hu
        exact (Option.some.inj hu) ▸ hyi
      · rw [KSet.addElem_pos_of_ne _ hue] at hu
        exact hxy u j hu
    have hdiff : y.supp \ x'.supp = (y.supp \ x.supp).erase e := by
      ext u
      simp only [x', KSet.supp_addElem, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    have hcard' : (y.supp \ x'.supp).card = m := by
      rw [hdiff, Finset.card_erase_of_mem he, hcard]
      omega
    have hih := ih x' y hx'y hcard'
    have hsum_le : ∑ u ∈ y.supp \ x'.supp, marginalGainAt f x' y u ≤
        ∑ u ∈ y.supp \ x'.supp, marginalGainAt f x y u := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hu_mem : u ∈ y.supp ∧ u ∉ x'.supp := Finset.mem_sdiff.mp hu
      have hx'u : x'.pos u = none := KSet.notMem_supp_iff.mp hu_mem.2
      simp only [marginalGainAt]
      cases hyu : y.pos u with
      | none => exact le_rfl
      | some j => exact (isOrthantSubmodular_iff f).mp horth x x' hxx' u hx'u j
    have hsplit : ∑ u ∈ y.supp \ x.supp, marginalGainAt f x y u =
        marginalGainAt f x y e + ∑ u ∈ y.supp \ x'.supp, marginalGainAt f x y u := by
      rw [hdiff, ← Finset.add_sum_erase _ _ he]
    have hme : marginalGainAt f x y e = f x' - f x := by
      rw [marginalGainAt_eq_of_pos f x y hyi, marginalGain_eq]
    linarith

/-- Specialization of telescoping subadditivity to `overwrite o s` (`main.tex:420`):
$f(\mathbf{o}^j) - f(\mathbf{s}^j) \le \sum_{e \in \mathrm{supp}(\mathbf{o}) \setminus
\mathrm{supp}(\mathbf{s}^j)} \Delta_{(e, \mathbf{o}(e))} f(\mathbf{s}^j)$. -/
theorem IsKSubmodular.overwrite_sub_le_sum_marginalGain [Fintype V] [DecidableEq V]
    {f : KSet V k → ℝ} (hf : IsKSubmodular f) (o s : KSet V k) :
    f (KSet.overwrite o s) - f s ≤ ∑ e ∈ o.supp \ s.supp, marginalGainAt f s o e := by
  have h1 := hf.isOrthantSubmodular.sub_le_sum_marginalGain (KSet.le_overwrite_right o s)
  have hset : (KSet.overwrite o s).supp \ s.supp = o.supp \ s.supp := by
    rw [KSet.supp_overwrite]
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hset] at h1
  refine h1.trans (le_of_eq (Finset.sum_congr rfl fun e he ↦ ?_))
  have hes : s.pos e = none := KSet.notMem_supp_iff.mp (Finset.mem_sdiff.mp he).2
  simp [marginalGainAt, KSet.overwrite_pos, hes]

end Telescoping

/-! ## Upper Truncation (`main.tex:307, 319`) -/

section Truncation

variable {V : Type*} {k : ℕ}

/-- Truncating a monotone $k$-set function by a constant $c$ preserves monotonicity
(`main.tex:307`). -/
theorem IsMonotoneK.min_const [DecidableEq V] {f : KSet V k → ℝ}
    (hmono : IsMonotoneK f) (c : ℝ) : IsMonotoneK (fun x ↦ min (f x) c) := by
  rw [isMonotoneK_iff]
  intro x e hxe i
  exact min_le_min_right c ((isMonotoneK_iff f).mp hmono x e hxe i)

/-- Truncating a monotone $k$-submodular function by a constant $c$ preserves $k$-submodularity
(`main.tex:307, 319`). -/
theorem IsKSubmodular.min_const [Finite V] [DecidableEq V] {f : KSet V k → ℝ}
    (hf : IsKSubmodular f) (hmono : IsMonotoneK f) (c : ℝ) :
    IsKSubmodular (fun x ↦ min (f x) c) := by
  have hm : Monotone f := (isMonotoneK_iff_monotone f).mp hmono
  rw [isKSubmodular_iff]
  intro x y
  rcases le_total (f x) c with hx | hx <;> rcases le_total (f y) c with hy | hy
  · rw [min_eq_left hx, min_eq_left hy]
    exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans ((isKSubmodular_iff f).mp hf x y)
  · rw [min_eq_left hx, min_eq_right hy]
    have hinf : f (KSet.kInf x y) ≤ f x := hm (KSet.kInf_le_left x y)
    exact add_le_add ((min_le_left _ _).trans hinf) (min_le_right _ _)
  · rw [min_eq_right hx, min_eq_left hy]
    have hinf : f (KSet.kInf x y) ≤ f y := hm (KSet.kInf_le_right x y)
    have h1 : min (f (KSet.kInf x y)) c ≤ f y := (min_le_left _ _).trans hinf
    have h2 : min (f (KSet.kSup x y)) c ≤ c := min_le_right _ _
    linarith
  · rw [min_eq_right hx, min_eq_right hy]
    exact add_le_add (min_le_right _ _) (min_le_right _ _)

end Truncation

/-! ## Separable Sums, Modular Support Functions, and Product Revenue (`main.tex:493–498`) -/

section Constructors

variable {V : Type*} {k : ℕ}

/-- Nonnegative modular support function $f(\mathbf{x}) = \sum_{e \in \mathrm{supp}(\mathbf{x})}
w(e)$. -/
def modularSupportFn [Fintype V] (w : V → ℝ) (x : KSet V k) : ℝ :=
  ∑ e ∈ x.supp, w e

theorem modularSupportFn_eq [Fintype V] (w : V → ℝ) (x : KSet V k) :
    modularSupportFn w x = ∑ e ∈ x.supp, w e := by
  rfl

@[simp]
theorem modularSupportFn_empty [Fintype V] (w : V → ℝ) :
    modularSupportFn (k := k) w KSet.empty = 0 := by
  simp [modularSupportFn]

theorem modularSupportFn_nonneg [Fintype V] {w : V → ℝ} (hw : ∀ e, 0 ≤ w e) (x : KSet V k) :
    0 ≤ modularSupportFn w x :=
  Finset.sum_nonneg fun e _ ↦ hw e

theorem modularSupportFn_addElem [Fintype V] [DecidableEq V] {w : V → ℝ} {x : KSet V k} {e : V}
    (he : x.pos e = none) (i : Fin k) :
    modularSupportFn w (x.addElem e i) = modularSupportFn w x + w e := by
  have hnot : e ∉ x.supp := KSet.notMem_supp_iff.mpr he
  rw [modularSupportFn, KSet.supp_addElem, Finset.sum_insert hnot, modularSupportFn, add_comm]

theorem marginalGain_modularSupportFn [Fintype V] [DecidableEq V] {w : V → ℝ} {x : KSet V k}
    {e : V} (he : x.pos e = none) (i : Fin k) :
    marginalGain (modularSupportFn w) x e i = w e := by
  rw [marginalGain_eq, modularSupportFn_addElem he i]
  ring

theorem isMonotoneK_modularSupportFn [Fintype V] [DecidableEq V] {w : V → ℝ}
    (hw : ∀ e, 0 ≤ w e) : IsMonotoneK (modularSupportFn (k := k) w) := by
  rw [isMonotoneK_iff_marginalGain]
  intro x e he i
  rw [marginalGain_modularSupportFn he i]
  exact hw e

theorem isKSubmodular_modularSupportFn [Fintype V] {w : V → ℝ} (hw : ∀ e, 0 ≤ w e) :
    IsKSubmodular (modularSupportFn (k := k) w) := by
  classical
  rw [isKSubmodular_iff]
  intro x y
  have hsum : ∀ z : KSet V k, modularSupportFn w z =
      ∑ e : V, if e ∈ z.supp then w e else 0 := by
    intro z
    rw [modularSupportFn, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum, hsum, hsum, hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  simp only [KSet.mem_supp, KSet.kInf_pos, KSet.kSup_pos]
  cases hx : x.pos e <;> cases hy : y.pos e
  · simp
  · simp
  · simp
  · rename_i i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hw e]

/-- A coordinatewise sum $\sum_{i \in [k]} g_i(\mathrm{supp}_i(\mathbf{x}))$ of monotone
submodular set functions (in `Cslib.Algorithms.Lean.Submodular.IsSubmodular`) is monotone and
$k$-submodular. -/
theorem isMonotoneK_sum_suppAt [Fintype V] [DecidableEq V] {g : Fin k → Finset V → ℝ}
    (hmono : ∀ i, Monotone (g i)) :
    IsMonotoneK (fun x : KSet V k ↦ ∑ i : Fin k, g i (x.suppAt i)) := by
  rw [isMonotoneK_iff]
  intro x e hxe i
  exact Finset.sum_le_sum fun j _ ↦ hmono j (KSet.suppAt_mono (KSet.le_addElem hxe i) j)

theorem isKSubmodular_sum_suppAt [Fintype V] [DecidableEq V] {g : Fin k → Finset V → ℝ}
    (hmono : ∀ i, Monotone (g i))
    (hsub : ∀ i, Cslib.Algorithms.Lean.Submodular.IsSubmodular (g i)) :
    IsKSubmodular (fun x : KSet V k ↦ ∑ i : Fin k, g i (x.suppAt i)) := by
  rw [isKSubmodular_iff]
  intro x y
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hinf : (KSet.kInf x y).suppAt i = x.suppAt i ∩ y.suppAt i := KSet.suppAt_kInf x y i
  have hsup : (KSet.kSup x y).suppAt i ⊆ x.suppAt i ∪ y.suppAt i := by
    rw [KSet.suppAt_kSup]
    exact Finset.sdiff_subset
  have hm : g i ((KSet.kSup x y).suppAt i) ≤ g i (x.suppAt i ∪ y.suppAt i) := hmono i hsup
  have hs := hsub i (x.suppAt i) (y.suppAt i)
  rw [hinf]
  linarith

/-- Diminishing-returns inequality for concave powers `t ↦ t ^ a` with `0 ≤ a ≤ 1`:
for `0 ≤ x ≤ y` and `0 ≤ d`, `(y + d) ^ a + x ^ a ≤ y ^ a + (x + d) ^ a`. -/
private theorem rpow_add_sub_le {x y d a : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hd : 0 ≤ d)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (y + d) ^ a + x ^ a ≤ y ^ a + (x + d) ^ a := by
  by_cases hden : y + d - x = 0
  · have h1 : y = x := by linarith
    have h2 : d = 0 := by linarith
    subst h1; rw [h2]; linarith
  · have hpos : 0 < y + d - x := lt_of_le_of_ne (by linarith) (Ne.symm hden)
    have hconc := Real.concaveOn_rpow ha0 ha1
    set t : ℝ := d / (y + d - x)
    set s : ℝ := (y - x) / (y + d - x)
    have ht0 : 0 ≤ t := div_nonneg hd hpos.le
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hpos.le
    have hts : s + t = 1 := by
      dsimp only [s, t]
      field_simp [hpos.ne']
      ring
    have hts' : t + s = 1 := by linarith
    have h1 : s * x + t * (y + d) = x + d := by
      dsimp only [s, t]
      field_simp [hpos.ne']
      ring
    have h2 : t * x + s * (y + d) = y := by
      dsimp only [s, t]
      field_simp [hpos.ne']
      ring
    have hmem_yd : y + d ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
    have hc1 := hconc.2 (Set.mem_Ici.mpr hx) hmem_yd hs0 ht0 hts
    have hc2 := hconc.2 (Set.mem_Ici.mpr hx) hmem_yd ht0 hs0 hts'
    simp only [smul_eq_mul] at hc1 hc2
    rw [h1] at hc1
    rw [h2] at hc2
    have hsum : (s + t) * x ^ a + (t + s) * (y + d) ^ a ≤ (x + d) ^ a + y ^ a := by linarith
    rw [hts, hts', one_mul, one_mul] at hsum
    linarith

/-- Extended $k$-type Product Revenue utility function (`main.tex:496–498`):
$f(\mathbf{s}) = \sum_{u \in V} \sum_{i \in [k]}
\left(\sum_{v \in S_i} w_{uv}\right)^{\alpha_{u,i}}$. -/
noncomputable def revenueFn [Fintype V] (w : V → V → ℝ) (α : V → Fin k → ℝ) (s : KSet V k) : ℝ :=
  ∑ u : V, ∑ i : Fin k, (∑ v ∈ s.suppAt i, w u v) ^ (α u i)

theorem revenueFn_eq [Fintype V] (w : V → V → ℝ) (α : V → Fin k → ℝ) (s : KSet V k) :
    revenueFn w α s = ∑ u : V, ∑ i : Fin k, (∑ v ∈ s.suppAt i, w u v) ^ (α u i) := by
  rfl

theorem revenueFn_empty [Fintype V] (w : V → V → ℝ) {α : V → Fin k → ℝ}
    (hα : ∀ u i, 0 < α u i) : revenueFn w α KSet.empty = 0 := by
  simp only [revenueFn]
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  have hemp : (KSet.empty : KSet V k).suppAt i = ∅ := by
    ext v; simp
  rw [hemp, Finset.sum_empty, Real.zero_rpow (ne_of_gt (hα u i))]

theorem revenueFn_nonneg [Fintype V] {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v)
    (α : V → Fin k → ℝ) (s : KSet V k) : 0 ≤ revenueFn w α s := by
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
  exact Real.rpow_nonneg (Finset.sum_nonneg fun v _ ↦ hw u v) _

private theorem monotone_rpow_sum {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {a : ℝ} (ha : 0 ≤ a) :
    Monotone (fun S : Finset V ↦ (∑ v ∈ S, w v) ^ a) := by
  intro A B hAB
  exact Real.rpow_le_rpow (Finset.sum_nonneg fun v _ ↦ hw v)
    (Finset.sum_le_sum_of_subset_of_nonneg hAB fun v _ _ ↦ hw v) ha

private theorem isSubmodular_rpow_sum [DecidableEq V] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular (fun S : Finset V ↦ (∑ v ∈ S, w v) ^ a) := by
  intro A B
  dsimp only
  have h1 : ∑ v ∈ A ∪ B, w v = ∑ v ∈ B, w v + ∑ v ∈ A \ B, w v := by
    rw [Finset.union_comm, ← Finset.union_sdiff_self_eq_union,
      Finset.sum_union Finset.disjoint_sdiff]
  have hdisj : Disjoint (A ∩ B) (A \ B) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦ (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mp hv1).2
  have hpart : (A ∩ B) ∪ (A \ B) = A := by
    ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have h2 : ∑ v ∈ A, w v = ∑ v ∈ A ∩ B, w v + ∑ v ∈ A \ B, w v := by
    rw [← Finset.sum_union hdisj, hpart]
  have hx : 0 ≤ ∑ v ∈ A ∩ B, w v := Finset.sum_nonneg fun v _ ↦ hw v
  have hxy : ∑ v ∈ A ∩ B, w v ≤ ∑ v ∈ B, w v :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun v _ _ ↦ hw v
  have hd : 0 ≤ ∑ v ∈ A \ B, w v := Finset.sum_nonneg fun v _ ↦ hw v
  rw [h1, h2]
  have hc := rpow_add_sub_le hx hxy hd ha0 ha1
  linarith

/-- The extended $k$-type Product Revenue function is monotone (`main.tex:496–498`). -/
theorem isMonotoneK_revenueFn [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    (hw : ∀ u v, 0 ≤ w u v) {α : V → Fin k → ℝ} (hα : ∀ u i, 0 < α u i) :
    IsMonotoneK (revenueFn w α) := by
  have hswap : revenueFn w α = fun s : KSet V k ↦
      ∑ i : Fin k, ∑ u : V, (∑ v ∈ s.suppAt i, w u v) ^ (α u i) := by
    funext s
    exact Finset.sum_comm
  rw [hswap]
  refine isMonotoneK_sum_suppAt (V := V)
    (g := fun i S ↦ ∑ u : V, (∑ v ∈ S, w u v) ^ (α u i))
    (fun i A B hAB ↦ Finset.sum_le_sum fun u _ ↦ ?_)
  exact monotone_rpow_sum (hw u) (hα u i).le hAB

/-- The extended $k$-type Product Revenue function is $k$-submodular (`main.tex:496–498`). -/
theorem isKSubmodular_revenueFn [Fintype V] {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v)
    {α : V → Fin k → ℝ} (hα0 : ∀ u i, 0 < α u i) (hα1 : ∀ u i, α u i ≤ 1) :
    IsKSubmodular (revenueFn w α) := by
  classical
  have hswap : revenueFn w α = fun s : KSet V k ↦
      ∑ i : Fin k, ∑ u : V, (∑ v ∈ s.suppAt i, w u v) ^ (α u i) := by
    funext s
    exact Finset.sum_comm
  rw [hswap]
  refine isKSubmodular_sum_suppAt (V := V)
    (g := fun i S ↦ ∑ u : V, (∑ v ∈ S, w u v) ^ (α u i))
    (fun i A B hAB ↦ Finset.sum_le_sum fun u _ ↦ monotone_rpow_sum (hw u) (hα0 u i).le hAB)
    (fun i A B ↦ ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun u _ ↦ isSubmodular_rpow_sum (hw u) (hα0 u i).le (hα1 u i) A B

end Constructors

end Papers.arxiv_2511_00869

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songpon Sriwongsa, "Non-commuting graphs of
   projective spaces over central quotients of Lie algebras", arXiv:2505.00726,
   https://arxiv.org/abs/2505.00726. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Free
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Papers.arxiv_2505_00726.Defs

import PaperLib.Algebra.Lie.FreeLieAlgebra
import Mathlib.Algebra.FreeAlgebra
import Papers.arxiv_2505_00726.Isomorphism
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Embedding

/-!
# Commutative Transitivity and Complete Multipartiteness of Free Lie Algebras

Proof that every free Lie algebra over a field $K$ is commutative transitive (CT), via Bergman's
centralizer commutativity theorem for the free associative algebra $K\langle X \rangle \cong
K[\mathrm{FreeMonoid}\, X]$ and the PBW embedding of $\mathrm{FreeLieAlgebra}\, K\, X$ into
its universal enveloping algebra. Consequently, any free Lie algebra with trivial center has a
complete multipartite non-commuting graph, and triviality of the center holds whenever $|X| \neq 1$.

## Main declarations

- `Papers.arxiv_2505_00726.isCTLieAlgebra_freeLieAlgebra`: every free Lie algebra over a field
  is CT (Klep--Moravec Example 4.4).
- `Papers.arxiv_2505_00726.isCompleteMultipartite_freeLieAlgebra`: Corollary 3.6.
- `Papers.arxiv_2505_00726.center_freeLieAlgebra_eq_bot_of_nontrivial` and
  `Papers.arxiv_2505_00726.center_freeLieAlgebra_eq_bot_of_isEmpty`: triviality of the center
  of a free Lie algebra when $|\alpha| \neq 1$.
- `Papers.arxiv_2505_00726.isCompleteMultipartite_freeLieAlgebra_rat_bool`: non-vacuity witness
  over $\mathbb{Q}$ on two generators.

## Source correspondence

- `main.tex` (`arXiv:2505.00726`), Subsection `\ref{CT}`,
  Corollary 3.6 (`main.tex:517-521`), and Klep--Moravec (2010) Example 4.4 cited therein.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_00726

section FreeMonoidCentralizer

open scoped MonoidAlgebra

variable {K : Type*} {α : Type*} [Field K]

/-- Word-length degree of an element of the free monoid algebra `K[FreeMonoid α]`. -/
private noncomputable def monAlgDeg (f : K[FreeMonoid α]) : ℕ :=
  f.coeff.support.sup (fun w ↦ w.toList.length)

/-- Predicate stating that `f` is homogeneous of word length `m`. -/
private def IsHomog (m : ℕ) (f : K[FreeMonoid α]) : Prop :=
  ∀ w ∈ f.coeff.support, w.toList.length = m

/-- Homogeneous component of `f` of word length `m`. -/
private noncomputable def homPart (m : ℕ) (f : K[FreeMonoid α]) : K[FreeMonoid α] :=
  MonoidAlgebra.ofCoeff (f.coeff.filter (fun w ↦ w.toList.length = m))

/-- Top homogeneous component of `f`. -/
private noncomputable def topHom (f : K[FreeMonoid α]) : K[FreeMonoid α] :=
  homPart (monAlgDeg f) f

private lemma support_nonempty {f : K[FreeMonoid α]} (hf : f ≠ 0) : f.coeff.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr (by rwa [ne_eq, MonoidAlgebra.coeff_eq_zero])

private lemma IsHomog.coeff_eq_zero_of_ne {m : ℕ} {f : K[FreeMonoid α]} (hf : IsHomog m f)
    {w : FreeMonoid α} (hw : w.toList.length ≠ m) : f.coeff w = 0 :=
  by_contra fun h ↦ hw (hf w (Finsupp.mem_support_iff.mpr h))

private lemma monAlgDeg_zero : monAlgDeg (0 : K[FreeMonoid α]) = 0 := by
  simp [monAlgDeg]

private lemma monAlgDeg_neg (f : K[FreeMonoid α]) : monAlgDeg (-f) = monAlgDeg f := by
  simp [monAlgDeg]

private lemma monAlgDeg_le_iff {f : K[FreeMonoid α]} {d : ℕ} :
    monAlgDeg f ≤ d ↔ ∀ w ∈ f.coeff.support, w.toList.length ≤ d :=
  Finset.sup_le_iff

private lemma le_monAlgDeg_of_mem_support {f : K[FreeMonoid α]} {w : FreeMonoid α}
    (hw : w ∈ f.coeff.support) : w.toList.length ≤ monAlgDeg f :=
  Finset.le_sup (f := fun w : FreeMonoid α ↦ w.toList.length) hw

private lemma exists_mem_support_length_eq_monAlgDeg {f : K[FreeMonoid α]} (hf : f ≠ 0) :
    ∃ w ∈ f.coeff.support, w.toList.length = monAlgDeg f := by
  obtain ⟨w, hw, hsup⟩ :=
    Finset.exists_mem_eq_sup f.coeff.support (support_nonempty hf) (fun w ↦ w.toList.length)
  exact ⟨w, hw, hsup.symm⟩

private lemma coeff_homPart (m : ℕ) (f : K[FreeMonoid α]) (w : FreeMonoid α) :
    (homPart m f).coeff w = if w.toList.length = m then f.coeff w else 0 := rfl

private lemma isHomog_homPart (m : ℕ) (f : K[FreeMonoid α]) : IsHomog m (homPart m f) := by
  intro w hw
  rw [Finsupp.mem_support_iff, coeff_homPart] at hw
  split_ifs at hw with h
  · exact h
  · contradiction

private lemma isHomog_topHom (f : K[FreeMonoid α]) : IsHomog (monAlgDeg f) (topHom f) :=
  isHomog_homPart (monAlgDeg f) f

private lemma topHom_ne_zero {f : K[FreeMonoid α]} (hf : f ≠ 0) : topHom f ≠ 0 := by
  obtain ⟨w, hw, hlen⟩ := exists_mem_support_length_eq_monAlgDeg hf
  intro h0
  have hc : (topHom f).coeff w = 0 := by simp [h0]
  rw [topHom, coeff_homPart, ite_eq_left hlen] at hc
  exact Finsupp.mem_support_iff.mp hw hc

private lemma homPart_zero (m : ℕ) : homPart m (0 : K[FreeMonoid α]) = 0 := by
  apply MonoidAlgebra.coeff_injective; ext w; simp [coeff_homPart]

private lemma homPart_add (m : ℕ) (f g : K[FreeMonoid α]) :
    homPart m (f + g) = homPart m f + homPart m g := by
  apply MonoidAlgebra.coeff_injective; ext w
  simp only [coeff_homPart, MonoidAlgebra.coeff_add, Finsupp.add_apply]
  split_ifs <;> simp

private lemma homPart_sub (m : ℕ) (f g : K[FreeMonoid α]) :
    homPart m (f - g) = homPart m f - homPart m g := by
  apply MonoidAlgebra.coeff_injective; ext w
  have hsub : ∀ x y : K[FreeMonoid α], (x - y).coeff w = x.coeff w - y.coeff w := fun x y ↦
    DFunLike.congr_fun (map_sub (MonoidAlgebra.coeffAddEquiv (R := K) (M := FreeMonoid α)) x y) w
  rw [coeff_homPart, hsub, hsub, coeff_homPart, coeff_homPart]
  split_ifs <;> simp

private lemma homPart_smul (m : ℕ) (c : K) (f : K[FreeMonoid α]) :
    homPart m (c • f) = c • homPart m f := by
  apply MonoidAlgebra.coeff_injective; ext w
  simp only [coeff_homPart, MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma homPart_sum {ι : Type*} (m : ℕ) (s : Finset ι) (f : ι → K[FreeMonoid α]) :
    homPart m (∑ i ∈ s, f i) = ∑ i ∈ s, homPart m (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [homPart_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, homPart_add, ih]

private lemma monAlgDeg_add_le (f g : K[FreeMonoid α]) :
    monAlgDeg (f + g) ≤ max (monAlgDeg f) (monAlgDeg g) := by
  rw [monAlgDeg_le_iff]
  intro w hw
  rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_add, Finsupp.add_apply] at hw
  by_cases h1 : f.coeff w = 0
  · rw [h1, zero_add] at hw
    exact le_trans (le_monAlgDeg_of_mem_support (Finsupp.mem_support_iff.mpr hw)) (le_max_right _ _)
  · exact le_trans (le_monAlgDeg_of_mem_support (Finsupp.mem_support_iff.mpr h1)) (le_max_left _ _)

private lemma monAlgDeg_sub_le (f g : K[FreeMonoid α]) :
    monAlgDeg (f - g) ≤ max (monAlgDeg f) (monAlgDeg g) := by
  rw [sub_eq_add_neg]
  exact (monAlgDeg_add_le f (-g)).trans (by rw [monAlgDeg_neg])

private lemma monAlgDeg_smul_le (c : K) (f : K[FreeMonoid α]) :
    monAlgDeg (c • f) ≤ monAlgDeg f := by
  rw [monAlgDeg_le_iff]
  intro w hw
  rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hw
  exact le_monAlgDeg_of_mem_support (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hw))

private lemma monAlgDeg_sum_le {ι : Type*} (s : Finset ι) (f : ι → K[FreeMonoid α]) {d : ℕ}
    (h : ∀ i ∈ s, monAlgDeg (f i) ≤ d) : monAlgDeg (∑ i ∈ s, f i) ≤ d := by
  classical
  induction s using Finset.induction with
  | empty => simp [monAlgDeg_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (monAlgDeg_add_le _ _).trans
      (max_le (h i (Finset.mem_insert_self i s))
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

private lemma eq_algebraMap_of_monAlgDeg_zero {f : K[FreeMonoid α]} (hf : monAlgDeg f = 0) :
    f = algebraMap K K[FreeMonoid α] (f.coeff 1) := by
  apply MonoidAlgebra.coeff_injective; ext w
  rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self_apply]
  by_cases hw : w = 1
  · subst hw; simp [MonoidAlgebra.coeff_single]
  · have hlen : w.toList.length ≠ 0 := fun h0 ↦
      hw (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))
    have hnot : w ∉ f.coeff.support := fun hm ↦
      hlen (by have := le_monAlgDeg_of_mem_support hm; omega)
    rw [Finsupp.notMem_support_iff.mp hnot, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne hw]

private lemma monAlgDeg_eq_zero_iff (f : K[FreeMonoid α]) :
    monAlgDeg f = 0 ↔ f ∈ Set.range (algebraMap K K[FreeMonoid α]) := by
  constructor
  · intro hf; exact ⟨f.coeff 1, (eq_algebraMap_of_monAlgDeg_zero hf).symm⟩
  · rintro ⟨c, rfl⟩
    rw [← Nat.le_zero, monAlgDeg_le_iff]
    intro w hw
    rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self_apply,
      Finsupp.mem_support_iff, MonoidAlgebra.coeff_single] at hw
    by_cases hw1 : w = 1
    · rw [hw1, FreeMonoid.toList_one, List.length_nil]
    · simp [hw1] at hw

private lemma one_le_monAlgDeg_of_notMem_range {f : K[FreeMonoid α]}
    (hf : f ∉ Set.range (algebraMap K K[FreeMonoid α])) : 1 ≤ monAlgDeg f := by
  have hne : monAlgDeg f ≠ 0 := fun h0 ↦ hf ((monAlgDeg_eq_zero_iff f).mp h0)
  omega

private lemma monAlgDeg_one : monAlgDeg (1 : K[FreeMonoid α]) = 0 := by
  rw [monAlgDeg_eq_zero_iff]; exact ⟨1, map_one _⟩

private lemma homPart_zero_one : homPart 0 (1 : K[FreeMonoid α]) = 1 := by
  apply MonoidAlgebra.coeff_injective; ext w; rw [coeff_homPart]
  split_ifs with h
  · rfl
  · have hw1 : w ≠ 1 := fun h1 ↦ h (by rw [h1, FreeMonoid.toList_one, List.length_nil])
    simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Ne.symm hw1]

private lemma monAlgDeg_mul_le_of_le {m n : ℕ} {f g : K[FreeMonoid α]}
    (hf : monAlgDeg f ≤ m) (hg : monAlgDeg g ≤ n) : monAlgDeg (f * g) ≤ m + n := by
  classical
  rw [monAlgDeg_le_iff]
  intro w hw
  rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul] at hw
  by_contra hgt
  apply hw
  change ∑ w₁ ∈ f.coeff.support, ∑ w₂ ∈ g.coeff.support,
      (if w₁ * w₂ = w then f.coeff w₁ * g.coeff w₂ else 0) = 0
  refine Finset.sum_eq_zero fun w₁ hw₁ ↦ Finset.sum_eq_zero fun w₂ hw₂ ↦ ?_
  split_ifs with hmul
  · exfalso
    have h1 := monAlgDeg_le_iff.mp hf w₁ hw₁
    have h2 := monAlgDeg_le_iff.mp hg w₂ hw₂
    have hlen : w.toList.length = w₁.toList.length + w₂.toList.length := by
      rw [← hmul, FreeMonoid.toList_mul, List.length_append]
    omega
  · rfl

private lemma homPart_mul_of_deg_le {m n : ℕ} {f g : K[FreeMonoid α]}
    (hf : monAlgDeg f ≤ m) (hg : monAlgDeg g ≤ n) :
    homPart (m + n) (f * g) = homPart m f * homPart n g := by
  classical
  apply MonoidAlgebra.coeff_injective; ext w
  rw [coeff_homPart, MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_mul]
  change (if w.toList.length = m + n then
      ∑ w₁ ∈ f.coeff.support, ∑ w₂ ∈ g.coeff.support,
        (if w₁ * w₂ = w then f.coeff w₁ * g.coeff w₂ else 0) else 0) =
    ∑ w₁ ∈ (homPart m f).coeff.support, ∑ w₂ ∈ (homPart n g).coeff.support,
      (if w₁ * w₂ = w then (homPart m f).coeff w₁ * (homPart n g).coeff w₂ else 0)
  have hsub1 : (homPart m f).coeff.support ⊆ f.coeff.support := fun x hx ↦ by
    rw [Finsupp.mem_support_iff, coeff_homPart] at hx
    split_ifs at hx
    · exact Finsupp.mem_support_iff.mpr hx
    · contradiction
  have hsub2 : (homPart n g).coeff.support ⊆ g.coeff.support := fun y hy ↦ by
    rw [Finsupp.mem_support_iff, coeff_homPart] at hy
    split_ifs at hy
    · exact Finsupp.mem_support_iff.mpr hy
    · contradiction
  split_ifs with hlen
  · have hrhs :
        (∑ w₁ ∈ (homPart m f).coeff.support, ∑ w₂ ∈ (homPart n g).coeff.support,
          (if w₁ * w₂ = w then (homPart m f).coeff w₁ * (homPart n g).coeff w₂ else 0)) =
        ∑ w₁ ∈ f.coeff.support, ∑ w₂ ∈ g.coeff.support,
          (if w₁ * w₂ = w then (homPart m f).coeff w₁ * (homPart n g).coeff w₂ else 0) := by
      trans ∑ w₁ ∈ f.coeff.support, ∑ w₂ ∈ (homPart n g).coeff.support,
          (if w₁ * w₂ = w then (homPart m f).coeff w₁ * (homPart n g).coeff w₂ else 0)
      · refine Finset.sum_subset hsub1 fun w₁ _ hw₁_not ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
        simp [Finsupp.notMem_support_iff.mp hw₁_not]
      · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_subset hsub2 fun w₂ _ hw₂_not ↦ ?_
        simp [Finsupp.notMem_support_iff.mp hw₂_not]
    rw [hrhs]
    refine Finset.sum_congr rfl fun w₁ hw₁ ↦ Finset.sum_congr rfl fun w₂ hw₂ ↦ ?_
    split_ifs with hmul
    · have h1le := monAlgDeg_le_iff.mp hf w₁ hw₁
      have h2le := monAlgDeg_le_iff.mp hg w₂ hw₂
      have hsum : w₁.toList.length + w₂.toList.length = m + n := by
        rw [← List.length_append, ← FreeMonoid.toList_mul, hmul, hlen]
      rw [coeff_homPart, ite_eq_left (by omega), coeff_homPart, ite_eq_left (by omega)]
    · rfl
  · symm
    refine Finset.sum_eq_zero fun w₁ hw₁ ↦ Finset.sum_eq_zero fun w₂ hw₂ ↦ ?_
    split_ifs with hmul
    · exfalso; apply hlen
      rw [← hmul, FreeMonoid.toList_mul, List.length_append,
        isHomog_homPart m f w₁ hw₁, isHomog_homPart n g w₂ hw₂]
    · rfl

private lemma isHomog_mul {m n : ℕ} {p q : K[FreeMonoid α]}
    (hp : IsHomog m p) (hq : IsHomog n q) : IsHomog (m + n) (p * q) := by
  classical
  intro w hw
  rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul] at hw
  by_contra hne
  apply hw
  change ∑ w₁ ∈ p.coeff.support, ∑ w₂ ∈ q.coeff.support,
      (if w₁ * w₂ = w then p.coeff w₁ * q.coeff w₂ else 0) = 0
  refine Finset.sum_eq_zero fun w₁ hw₁ ↦ Finset.sum_eq_zero fun w₂ hw₂ ↦ ?_
  split_ifs with hmul
  · exfalso; apply hne
    rw [← hmul, FreeMonoid.toList_mul, List.length_append, hp w₁ hw₁, hq w₂ hw₂]
  · rfl

private lemma monAlgDeg_mul {f g : K[FreeMonoid α]} (hf : f ≠ 0) (hg : g ≠ 0) :
    monAlgDeg (f * g) = monAlgDeg f + monAlgDeg g := by
  have hne : homPart (monAlgDeg f + monAlgDeg g) (f * g) ≠ 0 := by
    rw [homPart_mul_of_deg_le le_rfl le_rfl]
    exact mul_ne_zero (topHom_ne_zero hf) (topHom_ne_zero hg)
  obtain ⟨w, hw⟩ := support_nonempty hne
  have hlen : w.toList.length = monAlgDeg f + monAlgDeg g :=
    isHomog_homPart (monAlgDeg f + monAlgDeg g) (f * g) w hw
  have hw_fg : w ∈ (f * g).coeff.support := by
    rw [Finsupp.mem_support_iff, coeff_homPart, ite_eq_left hlen] at hw
    exact Finsupp.mem_support_iff.mpr hw
  exact le_antisymm (monAlgDeg_mul_le_of_le le_rfl le_rfl)
    (hlen ▸ le_monAlgDeg_of_mem_support hw_fg)

private lemma topHom_mul {f g : K[FreeMonoid α]} (hf : f ≠ 0) (hg : g ≠ 0) :
    topHom (f * g) = topHom f * topHom g := by
  rw [topHom, monAlgDeg_mul hf hg]
  exact homPart_mul_of_deg_le le_rfl le_rfl

private lemma monAlgDeg_pow_and_topHom_pow {f : K[FreeMonoid α]} (hf : f ≠ 0) (k : ℕ) :
    monAlgDeg (f ^ k) = k * monAlgDeg f ∧ topHom (f ^ k) = (topHom f) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact ⟨monAlgDeg_one, by rw [topHom, monAlgDeg_one]; exact homPart_zero_one⟩
  | succ k ih =>
    have hfk : f ^ k ≠ 0 := pow_ne_zero k hf
    rw [pow_succ, monAlgDeg_mul hfk hf, topHom_mul hfk hf, ih.1, ih.2, pow_succ, add_mul, one_mul]
    exact ⟨rfl, rfl⟩

private lemma coeff_mul_of_isHomog {m : ℕ} {p : K[FreeMonoid α]}
    (hp : IsHomog m p) (q : K[FreeMonoid α]) {u : FreeMonoid α}
    (hu : u.toList.length = m) (v : FreeMonoid α) :
    (p * q).coeff (u * v) = p.coeff u * q.coeff v := by
  classical
  rw [MonoidAlgebra.coeff_mul]
  change ∑ w₁ ∈ p.coeff.support, ∑ w₂ ∈ q.coeff.support,
      (if w₁ * w₂ = u * v then p.coeff w₁ * q.coeff w₂ else 0) = p.coeff u * q.coeff v
  have huniq : ∀ w₁ ∈ p.coeff.support, ∀ w₂ ∈ q.coeff.support,
      w₁ * w₂ = u * v ↔ w₁ = u ∧ w₂ = v := by
    intro w₁ hw₁ w₂ hw₂
    constructor
    · intro heq
      have hlist : w₁.toList ++ w₂.toList = u.toList ++ v.toList := by
        rw [← FreeMonoid.toList_mul, ← FreeMonoid.toList_mul, heq]
      obtain ⟨h1, h2⟩ := List.append_inj hlist (by rw [hp w₁ hw₁, hu])
      exact ⟨FreeMonoid.ext h1, FreeMonoid.ext h2⟩
    · rintro ⟨rfl, rfl⟩; rfl
  by_cases hu_mem : u ∈ p.coeff.support
  · rw [Finset.sum_eq_single u]
    · by_cases hv_mem : v ∈ q.coeff.support
      · rw [Finset.sum_eq_single v]
        · rw [ite_eq_left rfl]
        · intro w₂ hw₂ hne
          rw [ite_eq_right fun h ↦ hne ((huniq u hu_mem w₂ hw₂).mp h).2]
        · exact fun hnot ↦ absurd hv_mem hnot
      · rw [Finsupp.notMem_support_iff.mp hv_mem, mul_zero]
        refine Finset.sum_eq_zero fun w₂ hw₂ ↦ ?_
        rw [ite_eq_right fun h ↦ hv_mem (((huniq u hu_mem w₂ hw₂).mp h).2 ▸ hw₂)]
    · intro w₁ hw₁ hne
      refine Finset.sum_eq_zero fun w₂ hw₂ ↦ ?_
      rw [ite_eq_right fun h ↦ hne ((huniq w₁ hw₁ w₂ hw₂).mp h).1]
    · exact fun hnot ↦ absurd hu_mem hnot
  · rw [Finsupp.notMem_support_iff.mp hu_mem, zero_mul]
    refine Finset.sum_eq_zero fun w₁ hw₁ ↦ Finset.sum_eq_zero fun w₂ hw₂ ↦ ?_
    rw [ite_eq_right fun h ↦ hu_mem (((huniq w₁ hw₁ w₂ hw₂).mp h).1 ▸ hw₁)]

private lemma hom_eq_mul_of_mul_eq_mul {da dc : ℕ} {a b c e : K[FreeMonoid α]}
    (ha : IsHomog da a) (hc : IsHomog dc c)
    (he0 : e ≠ 0) (hle : da ≤ dc) (heq : a * b = c * e) :
    ∃ r : K[FreeMonoid α], IsHomog (dc - da) r ∧ c = a * r := by
  classical
  obtain ⟨w₀, hw₀⟩ := support_nonempty he0
  have hw₀_nz : e.coeff w₀ ≠ 0 := Finsupp.mem_support_iff.mp hw₀
  let S : Finset (FreeMonoid α) :=
    b.coeff.support.image (fun w ↦ FreeMonoid.ofList (w.toList.take (dc - da)))
  let rCoeff : FreeMonoid α → K :=
    fun s ↦ if s.toList.length = dc - da then (e.coeff w₀)⁻¹ * b.coeff (s * w₀) else 0
  have hr_supp : ∀ s, rCoeff s ≠ 0 → s ∈ S := by
    intro s hs
    simp only [rCoeff] at hs
    split_ifs at hs with hslen
    · refine Finset.mem_image.mpr
        ⟨s * w₀, Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hs), ?_⟩
      apply FreeMonoid.ext
      rw [FreeMonoid.toList_ofList, FreeMonoid.toList_mul, ← hslen, List.take_left]
    · contradiction
  let r : K[FreeMonoid α] := MonoidAlgebra.ofCoeff (Finsupp.onFinset S rCoeff hr_supp)
  have hr_hom : IsHomog (dc - da) r := by
    intro s hs
    rw [Finsupp.mem_support_iff] at hs
    change rCoeff s ≠ 0 at hs
    simp only [rCoeff] at hs
    split_ifs at hs with h
    · exact h
    · contradiction
  refine ⟨r, hr_hom, ?_⟩
  apply MonoidAlgebra.coeff_injective; ext p
  by_cases hp : p.toList.length = dc
  · let p₁ : FreeMonoid α := FreeMonoid.ofList (p.toList.take da)
    let p₂ : FreeMonoid α := FreeMonoid.ofList (p.toList.drop da)
    have hp₁_len : p₁.toList.length = da := by simp [p₁, List.length_take, hp, hle]
    have hp₂_len : p₂.toList.length = dc - da := by simp [p₂, List.length_drop, hp]
    have hp₁₂ : p₁ * p₂ = p := FreeMonoid.ext (by simp [p₁, p₂, List.take_append_drop])
    have hcoeff_eq : (a * b).coeff (p₁ * (p₂ * w₀)) = (c * e).coeff (p * w₀) := by
      rw [← mul_assoc, hp₁₂, heq]
    rw [coeff_mul_of_isHomog ha b hp₁_len (p₂ * w₀),
      coeff_mul_of_isHomog hc e hp w₀] at hcoeff_eq
    have hc_val : c.coeff p = a.coeff p₁ * ((e.coeff w₀)⁻¹ * b.coeff (p₂ * w₀)) := by
      calc c.coeff p = (c.coeff p * e.coeff w₀) * (e.coeff w₀)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hw₀_nz, mul_one]
        _ = (a.coeff p₁ * b.coeff (p₂ * w₀)) * (e.coeff w₀)⁻¹ := by rw [← hcoeff_eq]
        _ = a.coeff p₁ * ((e.coeff w₀)⁻¹ * b.coeff (p₂ * w₀)) := by ring
    have hr_val : r.coeff p₂ = (e.coeff w₀)⁻¹ * b.coeff (p₂ * w₀) := by
      change rCoeff p₂ = _; simp [rCoeff, hp₂_len]
    rw [hc_val]
    conv_rhs => rw [← hp₁₂, coeff_mul_of_isHomog ha r hp₁_len p₂, hr_val]
  · rw [hc.coeff_eq_zero_of_ne hp, (isHomog_mul ha hr_hom).coeff_eq_zero_of_ne (by omega)]

private lemma hom_proportional_of_commute {d : ℕ} {y : K[FreeMonoid α]}
    (hy : IsHomog d y) (hy0 : y ≠ 0) (hd : 1 ≤ d) :
    ∀ m : ℕ, ∀ u v : K[FreeMonoid α],
      IsHomog m u → IsHomog m v → v ≠ 0 → u * y = y * u → v * y = y * v →
      ∃ c : K, u = c • v := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u v hu hv hv0 huy hvy
    by_cases hm0 : m = 0
    · subst hm0
      obtain ⟨w₁, hw₁⟩ := support_nonempty hv0
      have hw₁_eq : w₁ = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (hv w₁ hw₁))
      have hv1_nz : v.coeff 1 ≠ 0 := hw₁_eq ▸ Finsupp.mem_support_iff.mp hw₁
      refine ⟨u.coeff 1 * (v.coeff 1)⁻¹, MonoidAlgebra.coeff_injective ?_⟩
      ext w
      rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      by_cases hw : w = 1
      · subst hw; rw [inv_mul_cancel_right₀ hv1_nz]
      · have hlen : w.toList.length ≠ 0 := fun h0 ↦
          hw (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))
        rw [hu.coeff_eq_zero_of_ne hlen, hv.coeff_eq_zero_of_ne hlen, mul_zero]
    · by_cases hmd : m < d
      · obtain ⟨w₀, hw₀⟩ := support_nonempty hy0
        have hw₀_len : w₀.toList.length = d := hy w₀ hw₀
        have hw₀_nz : y.coeff w₀ ≠ 0 := Finsupp.mem_support_iff.mp hw₀
        let w₀p : FreeMonoid α := FreeMonoid.ofList (w₀.toList.take m)
        let w₀s : FreeMonoid α := FreeMonoid.ofList (w₀.toList.drop m)
        have hw₀p_len : w₀p.toList.length = m := by simp [w₀p, List.length_take, hw₀_len, hmd.le]
        have hw₀_split : w₀p * w₀s = w₀ :=
          FreeMonoid.ext (by simp [w₀p, w₀s, List.take_append_drop])
        have hrel : ∀ f : K[FreeMonoid α], IsHomog m f → f * y = y * f →
            ∀ b : FreeMonoid α, b.toList.length = m →
              y.coeff w₀ * f.coeff b = f.coeff w₀p * y.coeff (w₀s * b) := by
          intro f hf hfy b hb
          have hcoeff := congrArg (fun z : K[FreeMonoid α] ↦ z.coeff (w₀ * b)) hfy
          rw [coeff_mul_of_isHomog hy f hw₀_len b,
            show w₀ * b = w₀p * (w₀s * b) by rw [← hw₀_split, mul_assoc],
            coeff_mul_of_isHomog hf y hw₀p_len (w₀s * b)] at hcoeff
          exact hcoeff.symm
        obtain ⟨b₀, hb₀⟩ := support_nonempty hv0
        have hb₀_len : b₀.toList.length = m := hv b₀ hb₀
        have hv_prod : v.coeff w₀p * y.coeff (w₀s * b₀) = y.coeff w₀ * v.coeff b₀ :=
          (hrel v hv hvy b₀ hb₀_len).symm
        have hv_pref_nz : v.coeff w₀p ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hv_prod
          exact mul_ne_zero hw₀_nz (Finsupp.mem_support_iff.mp hb₀) hv_prod.symm
        refine ⟨u.coeff w₀p * (v.coeff w₀p)⁻¹, MonoidAlgebra.coeff_injective ?_⟩
        ext b
        rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        by_cases hb : b.toList.length = m
        · have hu_rel := hrel u hu huy b hb
          have hv_rel := hrel v hv hvy b hb
          have hmul : y.coeff w₀ * u.coeff b =
              y.coeff w₀ * (u.coeff w₀p * (v.coeff w₀p)⁻¹ * v.coeff b) := by
            calc y.coeff w₀ * u.coeff b = u.coeff w₀p * y.coeff (w₀s * b) := hu_rel
              _ = u.coeff w₀p * (v.coeff w₀p)⁻¹ * (v.coeff w₀p * y.coeff (w₀s * b)) := by
                  rw [mul_assoc, inv_mul_cancel_left₀ hv_pref_nz]
              _ = u.coeff w₀p * (v.coeff w₀p)⁻¹ * (y.coeff w₀ * v.coeff b) := by rw [← hv_rel]
              _ = y.coeff w₀ * (u.coeff w₀p * (v.coeff w₀p)⁻¹ * v.coeff b) := by ring
          exact mul_left_cancel₀ hw₀_nz hmul
        · rw [hu.coeff_eq_zero_of_ne hb, hv.coeff_eq_zero_of_ne hb, mul_zero]
      · obtain ⟨q₁, hq₁_hom, rfl⟩ := hom_eq_mul_of_mul_eq_mul hy hu hy0 (by omega) huy.symm
        obtain ⟨q₂, hq₂_hom, hvy_fac⟩ := hom_eq_mul_of_mul_eq_mul hy hv hy0 (by omega) hvy.symm
        have hq₂0 : q₂ ≠ 0 := fun h0 ↦ hv0 (by rw [hvy_fac, h0, mul_zero])
        have hq₁y : q₁ * y = y * q₁ := mul_left_cancel₀ hy0
          (by calc y * (q₁ * y) = y * q₁ * y := (mul_assoc _ _ _).symm
            _ = y * (y * q₁) := huy)
        have hq₂y : q₂ * y = y * q₂ := mul_left_cancel₀ hy0
          (by calc y * (q₂ * y) = y * q₂ * y := (mul_assoc _ _ _).symm
            _ = v * y := by rw [← hvy_fac]
            _ = y * v := hvy
            _ = y * (y * q₂) := by rw [hvy_fac])
        obtain ⟨c, hc⟩ := ih (m - d) (by omega) q₁ q₂ hq₁_hom hq₂_hom hq₂0 hq₁y hq₂y
        exact ⟨c, by rw [hc, hvy_fac, mul_smul_comm]⟩

private lemma hom_commute_of_commute {d : ℕ} {y : K[FreeMonoid α]}
    (hy : IsHomog d y) (hy0 : y ≠ 0) (hd : 1 ≤ d) :
    ∀ m n : ℕ, ∀ u v : K[FreeMonoid α],
      IsHomog m u → IsHomog n v → u * y = y * u → v * y = y * v → u * v = v * u := by
  suffices h : ∀ s m n : ℕ, m + n = s → ∀ u v : K[FreeMonoid α],
      IsHomog m u → IsHomog n v → u * y = y * u → v * y = y * v → u * v = v * u from
    fun m n u v hu hv huy hvy ↦ h (m + n) m n rfl u v hu hv huy hvy
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    have hlt_step : ∀ m n : ℕ, m + n = s → m < n → ∀ u v : K[FreeMonoid α],
        IsHomog m u → IsHomog n v → u * y = y * u → v * y = y * v → u * v = v * u := by
      intro m n hsum hmn u v hu hv huy hvy
      by_cases hu0 : u = 0
      · simp [hu0]
      by_cases hv0 : v = 0
      · simp [hv0]
      by_cases hm0 : m = 0
      · subst hm0
        have hdeg0 : monAlgDeg u = 0 := by
          rw [← Nat.le_zero, monAlgDeg_le_iff]; intro w hw; rw [hu w hw]
        rw [eq_algebraMap_of_monAlgDeg_zero hdeg0]
        exact Algebra.commutes _ v
      · by_cases hdn : d ≤ n
        · obtain ⟨q, hq_hom, rfl⟩ := hom_eq_mul_of_mul_eq_mul hy hv hy0 hdn hvy.symm
          have hqy : q * y = y * q := mul_left_cancel₀ hy0
            (by calc y * (q * y) = y * q * y := (mul_assoc _ _ _).symm
              _ = y * (y * q) := hvy)
          have huq := ih (m + (n - d)) (by omega) m (n - d) rfl u q hu hq_hom huy hqy
          calc u * (y * q) = u * y * q := (mul_assoc _ _ _).symm
            _ = y * u * q := by rw [huy]
            _ = y * (u * q) := mul_assoc _ _ _
            _ = y * (q * u) := by rw [huq]
            _ = y * q * u := (mul_assoc _ _ _).symm
        · obtain ⟨q₁, _, hy₁⟩ := hom_eq_mul_of_mul_eq_mul hu hy hu0 (by omega) huy
          obtain ⟨q₂, _, hy₂⟩ := hom_eq_mul_of_mul_eq_mul hv hy hv0 (by omega) hvy
          have hq₂0 : q₂ ≠ 0 := fun h0 ↦ hy0 (by rw [hy₂, h0, mul_zero])
          obtain ⟨r, hr_hom, rfl⟩ :=
            hom_eq_mul_of_mul_eq_mul hu hv hq₂0 hmn.le (hy₁.symm.trans hy₂)
          have hry : r * y = y * r := by
            apply mul_left_cancel₀ hu0
            calc u * (r * y) = u * r * y := (mul_assoc _ _ _).symm
              _ = y * (u * r) := hvy
              _ = y * u * r := (mul_assoc _ _ _).symm
              _ = u * y * r := by rw [← huy]
              _ = u * (y * r) := mul_assoc _ _ _
          have hur := ih (m + (n - m)) (by omega) m (n - m) rfl u r hu hr_hom huy hry
          calc u * (u * r) = u * (r * u) := by rw [hur]
            _ = u * r * u := (mul_assoc _ _ _).symm
    intro m n hsum u v hu hv huy hvy
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · exact hlt_step m n hsum hmn u v hu hv huy hvy
    · by_cases hv0 : v = 0
      · simp [hv0]
      obtain ⟨c, rfl⟩ := hom_proportional_of_commute hy hy0 hd m u v hu hv hv0 huy hvy
      rw [smul_mul_assoc, mul_smul_comm]
    · exact (hlt_step n m (by omega) hnm v u hv hu hvy huy).symm

private lemma commutator_pow_eq_sum {R : Type*} [Ring R] (u v : R) (a : ℕ) :
    u ^ a * v - v * u ^ a =
      ∑ k ∈ Finset.range a, u ^ k * (u * v - v * u) * u ^ (a - 1 - k) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hrem : ∑ k ∈ Finset.range a, u ^ k * (u * v - v * u) * u ^ (a - k) =
        (∑ k ∈ Finset.range a, u ^ k * (u * v - v * u) * u ^ (a - 1 - k)) * u := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hk_eq : a - k = a - 1 - k + 1 := by omega
      simp only [hk_eq, pow_succ, mul_assoc]
    rw [hrem, ← ih, pow_succ]
    noncomm_ring

private lemma bezout_cast_ne_zero {a b : ℕ} (hcop : Nat.gcd a b = 1) :
    (a : K) ≠ 0 ∨ (b : K) ≠ 0 := by
  by_contra hboth
  push Not at hboth
  have h1 : (1 : K) = (a : K) * (Nat.gcdA a b : K) + (b : K) * (Nat.gcdB a b : K) := by
    have := congrArg (Int.cast : ℤ → K) (Nat.gcd_eq_gcd_ab a b)
    simpa [hcop] using this
  rw [hboth.1, hboth.2, zero_mul, zero_mul, add_zero] at h1
  exact one_ne_zero h1

private lemma commute_drop_step {y p q : K[FreeMonoid α]}
    (hy : y ∉ Set.range (algebraMap K K[FreeMonoid α]))
    (hpy : p * y = y * p) (hqy : q * y = y * q) (hpq_ne : p * q ≠ q * p)
    (ha_nz : ((monAlgDeg q / Nat.gcd (monAlgDeg p) (monAlgDeg q) : ℕ) : K) ≠ 0) :
    ∃ p' q' : K[FreeMonoid α], p' * y = y * p' ∧ q' * y = y * q' ∧ p' * q' ≠ q' * p' ∧
      monAlgDeg p' + monAlgDeg q' - monAlgDeg (p' * q' - q' * p') <
        monAlgDeg p + monAlgDeg q - monAlgDeg (p * q - q * p) := by
  have hy0 : y ≠ 0 := fun h0 ↦ hy ⟨0, by rw [map_zero, h0]⟩
  have htop_y_hom : IsHomog (monAlgDeg y) (topHom y) := isHomog_topHom y
  have htop_y0 : topHom y ≠ 0 := topHom_ne_zero hy0
  have hdy : 1 ≤ monAlgDeg y := one_le_monAlgDeg_of_notMem_range hy
  have htop_comm : ∀ f : K[FreeMonoid α], f * y = y * f →
      topHom f * topHom y = topHom y * topHom f := fun f hfy ↦ by
    calc topHom f * topHom y = homPart (monAlgDeg f + monAlgDeg y) (f * y) :=
          (homPart_mul_of_deg_le le_rfl le_rfl).symm
      _ = homPart (monAlgDeg y + monAlgDeg f) (y * f) := by rw [hfy, add_comm]
      _ = topHom y * topHom f := homPart_mul_of_deg_le le_rfl le_rfl
  let w := p * q - q * p
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hpq_ne
  have hp0 : p ≠ 0 := fun h0 ↦ hpq_ne (by simp [h0])
  have hq0 : q ≠ 0 := fun h0 ↦ hpq_ne (by simp [h0])
  have hwy : w * y = y * w := by
    calc (p * q - q * p) * y = p * (q * y) - q * (p * y) := by rw [sub_mul, mul_assoc, mul_assoc]
      _ = p * (y * q) - q * (y * p) := by rw [hqy, hpy]
      _ = (p * y) * q - (q * y) * p := by rw [← mul_assoc, ← mul_assoc]
      _ = (y * p) * q - (y * q) * p := by rw [hpy, hqy]
      _ = y * (p * q - q * p) := by rw [mul_assoc, mul_assoc, mul_sub]
  have htop_pq : topHom p * topHom q = topHom q * topHom p :=
    hom_commute_of_commute htop_y_hom htop_y0 hdy _ _ (topHom p) (topHom q)
      (isHomog_topHom p) (isHomog_topHom q) (htop_comm p hpy) (htop_comm q hqy)
  have htop_pw : topHom p * topHom w = topHom w * topHom p :=
    hom_commute_of_commute htop_y_hom htop_y0 hdy _ _ (topHom p) (topHom w)
      (isHomog_topHom p) (isHomog_topHom w) (htop_comm p hpy) (htop_comm w hwy)
  have hw_le : monAlgDeg w ≤ monAlgDeg p + monAlgDeg q := by
    refine (monAlgDeg_sub_le (p * q) (q * p)).trans (max_le ?_ ?_)
    · exact monAlgDeg_mul_le_of_le le_rfl le_rfl
    · rw [add_comm (monAlgDeg p)]; exact monAlgDeg_mul_le_of_le le_rfl le_rfl
  have hw_lt : monAlgDeg w < monAlgDeg p + monAlgDeg q := by
    refine lt_of_le_of_ne hw_le fun heq ↦ topHom_ne_zero hw0 ?_
    rw [topHom, heq, homPart_sub, homPart_mul_of_deg_le le_rfl le_rfl,
      add_comm (monAlgDeg p) (monAlgDeg q), homPart_mul_of_deg_le le_rfl le_rfl]
    change topHom p * topHom q - topHom q * topHom p = 0
    rw [htop_pq, sub_self]
  have hm1 : 1 ≤ monAlgDeg p := one_le_monAlgDeg_of_notMem_range fun ⟨c, hc⟩ ↦
    hpq_ne (hc ▸ Algebra.commutes c q)
  have hn1 : 1 ≤ monAlgDeg q := one_le_monAlgDeg_of_notMem_range fun ⟨c, hc⟩ ↦
    hpq_ne (hc ▸ (Algebra.commutes c p).symm)
  let m := monAlgDeg p; let n := monAlgDeg q; let g := Nat.gcd m n
  let a := n / g; let b := m / g
  change (a : K) ≠ 0 at ha_nz
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left n (by omega)
  have ha1 : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right m n)) hg0
  have hdeg_eq : a * m = b * n := by
    calc a * m = a * (g * b) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)]
      _ = (a * g) * b := (mul_assoc _ _ _).symm
      _ = n * b := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right m n)]
      _ = b * n := mul_comm _ _
  have hqb0 : q ^ b ≠ 0 := pow_ne_zero b hq0
  obtain ⟨hdeg_pa, _⟩ := monAlgDeg_pow_and_topHom_pow hp0 a
  obtain ⟨hdeg_qb, _⟩ := monAlgDeg_pow_and_topHom_pow hq0 b
  have hpa_y : p ^ a * y = y * p ^ a := (Commute.pow_left hpy a).eq
  have hqb_y : q ^ b * y = y * q ^ b := (Commute.pow_left hqy b).eq
  obtain ⟨c, hc⟩ := hom_proportional_of_commute htop_y_hom htop_y0 hdy (a * m)
    (topHom (p ^ a)) (topHom (q ^ b)) (by rw [← hdeg_pa]; exact isHomog_topHom _)
    (by rw [hdeg_eq, ← hdeg_qb]; exact isHomog_topHom _) (topHom_ne_zero hqb0)
    (htop_comm _ hpa_y) (htop_comm _ hqb_y)
  let h := p ^ a - c • q ^ b
  have hhy : h * y = y * h := by
    simp only [h, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hpa_y, hqb_y]
  have hhom_h : homPart (a * m) h = 0 := by
    have hpa_top : homPart (a * m) (p ^ a) = topHom (p ^ a) := by rw [← hdeg_pa]; rfl
    have hqb_top : homPart (a * m) (q ^ b) = topHom (q ^ b) := by rw [hdeg_eq, ← hdeg_qb]; rfl
    rw [homPart_sub, homPart_smul, hpa_top, hqb_top, hc, sub_self]
  have hdeg_h_le : monAlgDeg h ≤ a * m :=
    (monAlgDeg_sub_le _ _).trans
      (max_le (by rw [hdeg_pa]) ((monAlgDeg_smul_le c _).trans (by rw [hdeg_qb, hdeg_eq])))
  have hsum_comm : h * q - q * h = ∑ k ∈ Finset.range a, p ^ k * w * p ^ (a - 1 - k) := by
    have hqb_q : q ^ b * q = q * q ^ b := (Commute.pow_self q b).eq
    have hcomm_hq : h * q - q * h = p ^ a * q - q * p ^ a := by
      simp only [h, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hqb_q]; abel
    rw [hcomm_hq, commutator_pow_eq_sum]
  let target := (a - 1) * m + monAlgDeg w
  have hk_sum : ∀ k < a, k * m + monAlgDeg w + (a - 1 - k) * m = target := fun k hk ↦ by
    have hka : k + (a - 1 - k) = a - 1 := by omega
    calc k * m + monAlgDeg w + (a - 1 - k) * m
        = (k + (a - 1 - k)) * m + monAlgDeg w := by ring
      _ = target := by rw [hka]
  have hdeg_hq_le : monAlgDeg (h * q - q * h) ≤ target := by
    rw [hsum_comm]
    refine monAlgDeg_sum_le (Finset.range a) _ fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [← hk_sum k hk]
    exact monAlgDeg_mul_le_of_le
      (monAlgDeg_mul_le_of_le (by rw [(monAlgDeg_pow_and_topHom_pow hp0 k).1]) le_rfl)
      (by rw [(monAlgDeg_pow_and_topHom_pow hp0 (a - 1 - k)).1])
  have hhom_hq : homPart target (h * q - q * h) =
      algebraMap K K[FreeMonoid α] (a : K) * ((topHom p) ^ (a - 1) * topHom w) := by
    rw [hsum_comm, homPart_sum]
    have hterm : ∀ k ∈ Finset.range a,
        homPart target (p ^ k * w * p ^ (a - 1 - k)) = (topHom p) ^ (a - 1) * topHom w := by
      intro k hk
      rw [Finset.mem_range] at hk
      obtain ⟨hdeg_pk, htop_pk⟩ := monAlgDeg_pow_and_topHom_pow hp0 k
      obtain ⟨hdeg_pak, htop_pak⟩ := monAlgDeg_pow_and_topHom_pow hp0 (a - 1 - k)
      have h1_le : monAlgDeg (p ^ k * w) ≤ k * m + monAlgDeg w :=
        monAlgDeg_mul_le_of_le (by rw [hdeg_pk]) le_rfl
      have hpk_top : homPart (k * m) (p ^ k) = topHom (p ^ k) := by rw [← hdeg_pk]; rfl
      have hpak_top : homPart ((a - 1 - k) * m) (p ^ (a - 1 - k)) = topHom (p ^ (a - 1 - k)) := by
        rw [← hdeg_pak]; rfl
      rw [← hk_sum k hk, homPart_mul_of_deg_le h1_le (by rw [hdeg_pak]),
        homPart_mul_of_deg_le (by rw [hdeg_pk]) le_rfl, hpk_top, hpak_top, htop_pk, htop_pak]
      change topHom p ^ k * topHom w * topHom p ^ (a - 1 - k) = topHom p ^ (a - 1) * topHom w
      have hcomm_pow : topHom w * (topHom p) ^ (a - 1 - k) =
          (topHom p) ^ (a - 1 - k) * topHom w := (Commute.pow_right htop_pw.symm (a - 1 - k)).eq
      have hk_add : k + (a - 1 - k) = a - 1 := by omega
      rw [mul_assoc, hcomm_pow, ← mul_assoc, ← pow_add, hk_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← map_natCast (algebraMap K K[FreeMonoid α]) a]
  have hhom_hq_nz : homPart target (h * q - q * h) ≠ 0 := by
    rw [hhom_hq]
    refine mul_ne_zero (fun h0 ↦ ha_nz ((algebraMap K K[FreeMonoid α]).injective
      (by simpa only [map_zero] using h0))) ?_
    exact mul_ne_zero (pow_ne_zero _ (topHom_ne_zero hp0)) (topHom_ne_zero hw0)
  have hhq_ne : h * q ≠ q * h := fun heq ↦ hhom_hq_nz (by rw [heq, sub_self, homPart_zero])
  have hh0 : h ≠ 0 := fun h0 ↦ hhq_ne (by simp [h0])
  have hdeg_h_lt : monAlgDeg h < a * m :=
    lt_of_le_of_ne hdeg_h_le fun heq ↦ topHom_ne_zero hh0 (by rw [topHom, heq, hhom_h])
  have hdeg_hq_eq : monAlgDeg (h * q - q * h) = target := by
    obtain ⟨z, hz⟩ := support_nonempty hhom_hq_nz
    have hz_len : z.toList.length = target := isHomog_homPart target (h * q - q * h) z hz
    have hz_supp : z ∈ (h * q - q * h).coeff.support := by
      rw [Finsupp.mem_support_iff, coeff_homPart, ite_eq_left hz_len] at hz
      exact Finsupp.mem_support_iff.mpr hz
    exact le_antisymm hdeg_hq_le (hz_len ▸ le_monAlgDeg_of_mem_support hz_supp)
  refine ⟨h, q, hhy, hqy, hhq_ne, ?_⟩
  rw [hdeg_hq_eq]
  rcases a with _ | a'
  · omega
  · have ham_eq : (a' + 1) * m = a' * m + m := Nat.succ_mul a' m
    dsimp only [target]; rw [Nat.add_sub_cancel]; rw [ham_eq] at hdeg_h_lt
    change monAlgDeg h + n - (a' * m + monAlgDeg w) < m + n - monAlgDeg w
    change monAlgDeg w < m + n at hw_lt; omega

private theorem commute_of_commute_notMem_range {y u v : K[FreeMonoid α]}
    (hy : y ∉ Set.range (algebraMap K K[FreeMonoid α]))
    (huy : u * y = y * u) (hvy : v * y = y * v) : u * v = v * u := by
  by_contra huv_ne
  let P : ℕ → Prop := fun δ ↦ ∃ a b : K[FreeMonoid α],
    a * y = y * a ∧ b * y = y * b ∧ a * b ≠ b * a ∧
    monAlgDeg a + monAlgDeg b - monAlgDeg (a * b - b * a) = δ
  have hexP : ∃ δ, P δ := ⟨_, u, v, huy, hvy, huv_ne, rfl⟩
  classical
  obtain ⟨u₀, v₀, hu₀y, hv₀y, hu₀v₀_ne, hδ₀⟩ := Nat.find_spec hexP
  let g := Nat.gcd (monAlgDeg u₀) (monAlgDeg v₀)
  have hcop : Nat.gcd (monAlgDeg u₀ / g) (monAlgDeg v₀ / g) = 1 := by
    have hm_pos : 0 < monAlgDeg u₀ := one_le_monAlgDeg_of_notMem_range fun ⟨c, hc⟩ ↦
      hu₀v₀_ne (hc ▸ Algebra.commutes c v₀)
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left (monAlgDeg v₀) hm_pos
    have hgcd_eq : g * Nat.gcd (monAlgDeg u₀ / g) (monAlgDeg v₀ / g) = g * 1 := by
      rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), mul_one]
    exact Nat.mul_left_cancel hg0 hgcd_eq
  rcases bezout_cast_ne_zero (K := K) hcop with hb_nz | ha_nz
  · have hg_comm : Nat.gcd (monAlgDeg v₀) (monAlgDeg u₀) = g := Nat.gcd_comm _ _
    obtain ⟨p', q', hp', hq', hpq', hlt⟩ :=
      commute_drop_step hy hv₀y hu₀y hu₀v₀_ne.symm (by rwa [hg_comm])
    have hswap : monAlgDeg v₀ + monAlgDeg u₀ - monAlgDeg (v₀ * u₀ - u₀ * v₀) = Nat.find hexP := by
      have hneg : v₀ * u₀ - u₀ * v₀ = -(u₀ * v₀ - v₀ * u₀) := by abel
      rw [hneg, monAlgDeg_neg, add_comm (monAlgDeg v₀)]; exact hδ₀
    exact Nat.find_min hexP (hswap ▸ hlt) ⟨p', q', hp', hq', hpq', rfl⟩
  · obtain ⟨p', q', hp', hq', hpq', hlt⟩ := commute_drop_step hy hu₀y hv₀y hu₀v₀_ne ha_nz
    exact Nat.find_min hexP (hδ₀ ▸ hlt) ⟨p', q', hp', hq', hpq', rfl⟩

end FreeMonoidCentralizer

section FreeLieTransport

open scoped MonoidAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma commute_of_lie_eq_zero_freeLieAlgebra {K : Type*} {α : Type*} [Field K]
    {x y : FreeLieAlgebra K α} (hy : y ≠ 0) (hxy : ⁅x, y⁆ = 0) :
    ∀ {z : FreeLieAlgebra K α}, ⁅z, y⁆ = 0 → ⁅x, z⁆ = 0 := by
  let ιU : FreeLieAlgebra K α →ₗ⁅K⁆ UniversalEnvelopingAlgebra K (FreeLieAlgebra K α) :=
    UniversalEnvelopingAlgebra.ι K
  let eUE : UniversalEnvelopingAlgebra K (FreeLieAlgebra K α) ≃ₐ[K] FreeAlgebra K α :=
    FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra K α
  let eMA : FreeAlgebra K α ≃ₐ[K] K[FreeMonoid α] :=
    FreeAlgebra.equivMonoidAlgebraFreeMonoid
  let toFreeAlg : FreeLieAlgebra K α →ₗ⁅K⁆ FreeAlgebra K α :=
    eUE.toAlgHom.toLieHom.comp ιU
  let toMonAlg : FreeLieAlgebra K α →ₗ⁅K⁆ K[FreeMonoid α] :=
    eMA.toAlgHom.toLieHom.comp toFreeAlg
  have htoFree_inj : Function.Injective toFreeAlg :=
    eUE.injective.comp (TauCeti.UniversalEnvelopingAlgebra.ι_injective K (FreeLieAlgebra K α))
  have htoMon_inj : Function.Injective toMonAlg :=
    eMA.injective.comp htoFree_inj
  have hinv_zero : ∀ w : FreeLieAlgebra K α, FreeAlgebra.algebraMapInv (toFreeAlg w) = 0 := by
    let ψ : FreeLieAlgebra K α →ₗ⁅K⁆ K :=
      (FreeAlgebra.algebraMapInv (R := K) (X := α)).toLieHom.comp toFreeAlg
    have hψ : ψ = 0 := by
      refine FreeLieAlgebra.hom_ext fun a ↦ ?_
      change FreeAlgebra.algebraMapInv
          (eUE (UniversalEnvelopingAlgebra.ι K (FreeLieAlgebra.of K a))) = 0
      have heUE_of : eUE (UniversalEnvelopingAlgebra.ι K (FreeLieAlgebra.of K a)) =
          FreeAlgebra.ι K a := by
        change (UniversalEnvelopingAlgebra.lift K (FreeLieAlgebra.lift K (FreeAlgebra.ι K)))
            (UniversalEnvelopingAlgebra.ι K (FreeLieAlgebra.of K a)) = FreeAlgebra.ι K a
        rw [UniversalEnvelopingAlgebra.lift_ι_apply, FreeLieAlgebra.lift_of_apply]
      rw [heUE_of, FreeAlgebra.algebraMapInv, FreeAlgebra.lift_ι_apply]; rfl
    exact fun w ↦ DFunLike.congr_fun hψ w
  have hy_notMem : toMonAlg y ∉ Set.range (algebraMap K K[FreeMonoid α]) := by
    rintro ⟨c, hc⟩
    have hc_free : toFreeAlg y = algebraMap K (FreeAlgebra K α) c := by
      apply eMA.injective
      change toMonAlg y = eMA (algebraMap K (FreeAlgebra K α) c)
      rw [eMA.commutes, hc]
    have hc0 : c = 0 := by
      calc c = FreeAlgebra.algebraMapInv (algebraMap K (FreeAlgebra K α) c) :=
            (FreeAlgebra.algebraMap_leftInverse c).symm
        _ = FreeAlgebra.algebraMapInv (toFreeAlg y) := by rw [hc_free]
        _ = 0 := hinv_zero y
    exact hy (htoFree_inj (by rw [hc_free, hc0, map_zero, map_zero]))
  have hcomm_xy : toMonAlg x * toMonAlg y = toMonAlg y * toMonAlg x := by
    have h0 := congrArg toMonAlg hxy
    rwa [LieHom.map_lie, map_zero, LieRing.of_associative_ring_bracket, sub_eq_zero] at h0
  intro z hzy
  have hcomm_zy : toMonAlg z * toMonAlg y = toMonAlg y * toMonAlg z := by
    have h0 := congrArg toMonAlg hzy
    rwa [LieHom.map_lie, map_zero, LieRing.of_associative_ring_bracket, sub_eq_zero] at h0
  apply htoMon_inj
  rw [LieHom.map_lie, map_zero, LieRing.of_associative_ring_bracket, sub_eq_zero]
  exact commute_of_commute_notMem_range hy_notMem hcomm_xy hcomm_zy

end FreeLieTransport

section MainTheorems

/-- Every free Lie algebra over a field $K$ is commutative transitive (CT): if $[x, y] = [y, z] = 0$
for nonzero elements $x, y, z$, then $[x, z] = 0$. -/
theorem isCTLieAlgebra_freeLieAlgebra (K : Type*) (α : Type*) [Field K] :
    IsCTLieAlgebra (FreeLieAlgebra K α) := by
  rw [isCTLieAlgebra_iff]
  intro x y z _ hy _ hxy hyz
  have hzy : ⁅z, y⁆ = 0 := by rw [← lie_skew, hyz, neg_zero]
  exact commute_of_lie_eq_zero_freeLieAlgebra hy hxy hzy

/-- If a free Lie algebra over a field $K$ has trivial center, then its non-commuting graph is a
complete multipartite graph. -/
theorem isCompleteMultipartite_freeLieAlgebra (K : Type*) (α : Type*) [Field K]
    (hZ : LieAlgebra.center K (FreeLieAlgebra K α) = ⊥) :
    (nonCommutingGraph K (FreeLieAlgebra K α)).IsCompleteMultipartite :=
  (isCTLieAlgebra_iff_isCompleteMultipartite K (FreeLieAlgebra K α) hZ).mp
    (isCTLieAlgebra_freeLieAlgebra K α)

/-- A free Lie algebra over a field $K$ on a nontrivial alphabet has trivial center. -/
theorem center_freeLieAlgebra_eq_bot_of_nontrivial (K : Type*) (α : Type*) [Field K]
    [Nontrivial α] : LieAlgebra.center K (FreeLieAlgebra K α) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [LieSubmodule.mem_bot]
  by_contra hz0
  have hna : ¬ IsLieAbelian (FreeLieAlgebra K α) :=
    FreeLieAlgebra.not_isLieAbelian_of_nontrivial K
  rw [isLieAbelian_iff_forall_lie_eq_zero] at hna
  push Not at hna
  obtain ⟨x, y, hxy⟩ := hna
  have hx0 : x ≠ 0 := fun h0 ↦ hxy (by rw [h0, zero_lie])
  have hy0 : y ≠ 0 := fun h0 ↦ hxy (by rw [h0, lie_zero])
  have hxz : ⁅x, z⁆ = 0 := by
    rw [← lie_skew, (mem_center_iff K _).mp hz x, neg_zero]
  have hzy : ⁅z, y⁆ = 0 := (mem_center_iff K _).mp hz y
  exact hxy
    ((isCTLieAlgebra_iff _).mp (isCTLieAlgebra_freeLieAlgebra K α) x z y hx0 hz0 hy0 hxz hzy)

/-- A free Lie algebra over a field $K$ on an empty alphabet is trivial and hence has trivial
center. -/
theorem center_freeLieAlgebra_eq_bot_of_isEmpty (K : Type*) (α : Type*) [Field K] [IsEmpty α] :
    LieAlgebra.center K (FreeLieAlgebra K α) = ⊥ := by
  rw [eq_bot_iff]
  intro z _
  rw [LieSubmodule.mem_bot]
  have hid : (LieHom.id : FreeLieAlgebra K α →ₗ⁅K⁆ FreeLieAlgebra K α) = 0 :=
    FreeLieAlgebra.hom_ext fun a ↦ isEmptyElim a
  exact DFunLike.congr_fun hid z

/-- Non-vacuity witness over $\mathbb{Q}$ on two generators: $\mathrm{FreeLieAlgebra}\,\mathbb{Q}\,
\mathrm{Bool}$ is non-abelian, has trivial center, and has a nontrivial complete multipartite
non-commuting graph. -/
theorem isCompleteMultipartite_freeLieAlgebra_rat_bool :
    ¬ IsLieAbelian (FreeLieAlgebra ℚ Bool) ∧
    LieAlgebra.center ℚ (FreeLieAlgebra ℚ Bool) = ⊥ ∧
    (nonCommutingGraph ℚ (FreeLieAlgebra ℚ Bool)).IsCompleteMultipartite ∧
    Nontrivial (Projectivization ℚ
      (FreeLieAlgebra ℚ Bool ⧸ LieAlgebra.center ℚ (FreeLieAlgebra ℚ Bool))) := by
  have hna : ¬ IsLieAbelian (FreeLieAlgebra ℚ Bool) :=
    FreeLieAlgebra.not_isLieAbelian_of_nontrivial ℚ
  have hZ : LieAlgebra.center ℚ (FreeLieAlgebra ℚ Bool) = ⊥ :=
    center_freeLieAlgebra_eq_bot_of_nontrivial ℚ Bool
  have hCM : (nonCommutingGraph ℚ (FreeLieAlgebra ℚ Bool)).IsCompleteMultipartite :=
    isCompleteMultipartite_freeLieAlgebra ℚ Bool hZ
  obtain ⟨u, v, huv⟩ := (not_isLieAbelian_iff_exists_adj ℚ (FreeLieAlgebra ℚ Bool)).mp hna
  exact ⟨hna, hZ, hCM, ⟨⟨u, v, (nonCommutingGraph ℚ _).ne_of_adj huv⟩⟩⟩

end MainTheorems

end Papers.arxiv_2505_00726

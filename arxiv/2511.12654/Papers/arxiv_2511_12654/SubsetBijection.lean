module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-!
# Subset-to-Partition Bijection and Weight Ratios

This module formalizes the combinatorial bijection between $m$-element subsets of
$\{0, \dots, N-1\}$ and bounded weakly decreasing integer vectors of length $m$, together with
the connection to integer partitions and the exact likelihood-ratio formula for the determinantal
mixture weights in Section 2 of Kopelevitch, *The Ginibre Ensemble Conditioned on an Overcrowding
Event* (`arXiv:2511.12654`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2511_12654

public section

/-! ### Overcrowding count and subset-to-partition bijection -/

/-- The overcrowding eigenvalue count $N_c = \lfloor c N \rfloor$. -/
noncomputable def overcrowdingCount (c : ℝ) (N : ℕ) : ℕ :=
  Nat.floor (c * (N : ℝ))

/-- Definitional unfolding of `overcrowdingCount`. -/
theorem overcrowdingCount_def (c : ℝ) (N : ℕ) :
    overcrowdingCount c N = Nat.floor (c * (N : ℝ)) := by
  dsimp only [overcrowdingCount]

/-- When $c \le 1$, the overcrowding count $\lfloor c N \rfloor$ is at most $N$. -/
theorem overcrowdingCount_le_of_le_one {c : ℝ} (hc : c ≤ 1) (N : ℕ) :
    overcrowdingCount c N ≤ N := by
  rw [overcrowdingCount_def]
  apply Nat.floor_le_of_le
  calc
    c * (N : ℝ) ≤ 1 * (N : ℝ) := by gcongr
    _ = (N : ℝ) := one_mul _

/-- Subsets $J \subseteq \{0, \dots, N - 1\}$ of fixed cardinality $m$. -/
@[expose] def SubsetOfCard (N m : ℕ) : Type :=
  {J : Finset (Fin N) // J.card = m}

/-- Weakly decreasing vectors $v \in \mathbb{N}^m$ bounded above by $N - m$, representing
$\{\mathbf{n} \in \mathbb{Z}^m : N - m \ge n_1 \ge \dots \ge n_m \ge 0\}$ in 0-based indexing. -/
@[expose] def PartitionVec (N m : ℕ) : Type :=
  {v : Fin m → ℕ // Antitone v ∧ ∀ i : Fin m, v i ≤ N - m}

@[ext]
theorem SubsetOfCard.ext {N m : ℕ} {J₁ J₂ : SubsetOfCard N m} (h : J₁.1 = J₂.1) : J₁ = J₂ :=
  Subtype.ext h

@[ext]
theorem PartitionVec.ext {N m : ℕ} {v₁ v₂ : PartitionVec N m} (h : v₁.1 = v₂.1) : v₁ = v₂ :=
  Subtype.ext h

instance instFintypeSubsetOfCard (N m : ℕ) : Fintype (SubsetOfCard N m) :=
  Fintype.ofEquiv (Finset.powersetCard m (Finset.univ : Finset (Fin N)))
    { toFun := fun J ↦ ⟨J.1, (Finset.mem_powersetCard.mp J.2).2⟩
      invFun := fun J ↦ ⟨J.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, J.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instFintypePartitionVec (N m : ℕ) : Fintype (PartitionVec N m) :=
  Fintype.ofEquiv {w : Fin m → Fin (N - m + 1) // Antitone w}
    { toFun := fun w ↦
        ⟨fun i ↦ (w.1 i).1, fun _ _ hij ↦ w.2 hij, fun i ↦ Nat.le_of_lt_succ (w.1 i).2⟩
      invFun := fun v ↦
        ⟨fun i ↦ ⟨v.1 i, Nat.lt_succ_of_le (v.2.2 i)⟩, fun _ _ hij ↦ v.2.1 hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instDecidableEqPartitionVec (N m : ℕ) : DecidableEq (PartitionVec N m) :=
  fun v₁ v₂ ↦ decidable_of_iff (v₁.1 = v₂.1) ⟨PartitionVec.ext, fun h ↦ congrArg Subtype.val h⟩

private theorem strictMono_fin_nat_add_le {m : ℕ} {f : Fin m → ℕ} (hf : StrictMono f)
    {i j : Fin m} (hij : i ≤ j) : f i + (j.1 - i.1) ≤ f j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  have hstep : ∀ (k : ℕ) (hk : i.1 + k < m), f i + k ≤ f ⟨i.1 + k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp
    | succ k ih =>
      intro hk
      have hk' : i.1 + k < m := by omega
      have hlt : f ⟨i.1 + k, hk'⟩ < f ⟨i.1 + (k + 1), hk⟩ :=
        hf (Fin.lt_def.mpr (by dsimp only; omega))
      have hih := ih hk'
      omega
  have hj_eq : (⟨i.1 + d, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
  have hres := hstep d (by omega)
  rw [hj_eq] at hres
  omega

private theorem strictMono_fin_nat_ge_idx {m : ℕ} {f : Fin m → ℕ} (hf : StrictMono f)
    (i : Fin m) : i.1 ≤ f i := by
  let zeroFin : Fin m := ⟨0, Nat.zero_lt_of_lt i.2⟩
  have hle : zeroFin ≤ i := Fin.le_def.mpr (Nat.zero_le _)
  have hdiff := strictMono_fin_nat_add_le hf hle
  have hz : zeroFin.1 = 0 := rfl
  omega

private theorem strictMono_nat_le_top {m N : ℕ} {f : Fin m → Fin N} (hf : StrictMono f)
    (i : Fin m) : (f i).1 ≤ N - m + i.1 := by
  have hi : i.1 < m := i.2
  have hm_pos : 0 < m := Nat.zero_lt_of_lt hi
  let top : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
  have hle : i ≤ top := Fin.le_def.mpr (by dsimp [top]; omega)
  have hmono : StrictMono (fun k : Fin m ↦ (f k).1) := fun _ _ h ↦ Fin.lt_def.mp (hf h)
  have hdiff : (f i).1 + (top.1 - i.1) ≤ (f top).1 := strictMono_fin_nat_add_le hmono hle
  have htop : (f top).1 ≤ N - 1 := Nat.le_sub_one_of_lt (f top).2
  have htop_val : top.1 = m - 1 := rfl
  omega

private theorem strictMono_fin_eq_of_image_eq {m N : ℕ} {f g : Fin m → Fin N}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  suffices h : ∀ (idx : ℕ) (i : Fin m), i.1 = idx → f i = g i by
    ext i
    exact congrArg Fin.val (h i.1 i rfl)
  intro idx
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    intro i hidx
    have hmem_f : f i ∈ Finset.univ.image g :=
      him ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem_f
    have hmem_g : g i ∈ Finset.univ.image f :=
      him.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ i)
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem_g
    have hij : i ≤ j := by
      by_contra hlt
      push Not at hlt
      have h1 : f j = g j := ih j.1 (hidx ▸ hlt) j rfl
      have h2 : f j < f i := hf hlt
      rw [h1, hj] at h2
      exact lt_irrefl _ h2
    have hik : i ≤ k := by
      by_contra hlt
      push Not at hlt
      have h1 : f k = g k := ih k.1 (hidx ▸ hlt) k rfl
      have h2 : g k < g i := hg hlt
      rw [← h1, hk] at h2
      exact lt_irrefl _ h2
    have h1 : g i ≤ f i := by
      rw [← hj]
      exact hg.monotone hij
    have h2 : f i ≤ g i := by
      rw [← hk]
      exact hf.monotone hik
    exact le_antisymm h2 h1

/-- The strictly increasing enumeration $i \mapsto N - m + i - v_i$ of $\{0, \dots, N-1\}$
associated to a partition vector $v \in \mathrm{PartitionVec}(N, m)$ for $m \le N$. -/
def partitionVecEmb {N m : ℕ} (hm : m ≤ N) (v : PartitionVec N m) : Fin m ↪o Fin N :=
  OrderEmbedding.ofStrictMono
    (fun i : Fin m ↦ ⟨N - m + i.1 - v.1 i, by
      have hi := i.2
      have hv := v.2.2 i
      omega⟩)
    (fun i j hij ↦ by
      have hanti := v.2.1 hij.le
      have hvi := v.2.2 i
      have hhi := i.2
      have hhj := j.2
      simp only [Fin.lt_def] at hij ⊢
      omega)

@[simp]
theorem partitionVecEmb_apply_val {N m : ℕ} (hm : m ≤ N) (v : PartitionVec N m) (i : Fin m) :
    (partitionVecEmb hm v i).1 = N - m + i.1 - v.1 i := by
  simp only [partitionVecEmb, OrderEmbedding.ofStrictMono]
  rfl

private def subsetToPartitionVecFun {N m : ℕ} (hm : m ≤ N) (J : SubsetOfCard N m) :
    PartitionVec N m :=
  let x := J.1.orderEmbOfFin J.2
  have hx_mono : StrictMono (fun k : Fin m ↦ (x k).1) :=
    fun _ _ h ↦ Fin.lt_def.mp (x.strictMono h)
  ⟨fun i ↦ N - m + i.1 - (x i).1,
    fun i j hij ↦ by
      have hdiff : (x i).1 + (j.1 - i.1) ≤ (x j).1 := strictMono_fin_nat_add_le hx_mono hij
      have htop := strictMono_nat_le_top x.strictMono j
      simp only [Fin.le_def] at hij
      dsimp only
      omega,
    fun i ↦ by
      have hlow : i.1 ≤ (x i).1 := strictMono_fin_nat_ge_idx hx_mono i
      dsimp only
      omega⟩

private theorem subsetToPartitionVecFun_apply_val {N m : ℕ} (hm : m ≤ N) (J : SubsetOfCard N m)
    (i : Fin m) :
    (subsetToPartitionVecFun hm J).1 i = N - m + i.1 - (J.1.orderEmbOfFin J.2 i).1 :=
  rfl

/-- The canonical bijection between $m$-element subsets $J \subseteq \{0, \dots, N-1\}$ and
weakly decreasing vectors $v \in \mathbb{N}^m$ bounded above by $N - m$. -/
def subsetToPartitionVec {N m : ℕ} (hm : m ≤ N) : SubsetOfCard N m ≃ PartitionVec N m where
  toFun := subsetToPartitionVecFun hm
  invFun v :=
    ⟨Finset.univ.image (partitionVecEmb hm v), by
      rw [Finset.card_image_of_injective _ (partitionVecEmb hm v).injective, Finset.card_fin]⟩
  left_inv J := by
    apply SubsetOfCard.ext
    dsimp only
    let x := J.1.orderEmbOfFin J.2
    have hx_mono : StrictMono (fun k : Fin m ↦ (x k).1) :=
      fun _ _ h ↦ Fin.lt_def.mp (x.strictMono h)
    have hfx : partitionVecEmb hm (subsetToPartitionVecFun hm J) = x := by
      ext i
      have hlow : i.1 ≤ (x i).1 := strictMono_fin_nat_ge_idx hx_mono i
      have htop := strictMono_nat_le_top x.strictMono i
      rw [partitionVecEmb_apply_val, subsetToPartitionVecFun_apply_val]
      change N - m + i.1 - (N - m + i.1 - (x i).1) = (x i).1
      omega
    rw [hfx]
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, x]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem J.1 J.2 i
    · intro ha
      have hrange : a ∈ Set.range (J.1.orderEmbOfFin J.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact ha
      exact hrange
  right_inv v := by
    apply PartitionVec.ext
    ext i
    dsimp only
    let J : SubsetOfCard N m :=
      ⟨Finset.univ.image (partitionVecEmb hm v), by
        rw [Finset.card_image_of_injective _ (partitionVecEmb hm v).injective, Finset.card_fin]⟩
    have him : Finset.univ.image (J.1.orderEmbOfFin J.2) =
        Finset.univ.image (partitionVecEmb hm v) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        have hmem := Finset.orderEmbOfFin_mem J.1 J.2 k
        exact Finset.mem_image.mp hmem |>.imp fun _ h ↦ h.2
      · rintro ⟨k, hk⟩
        have hrange : a ∈ Set.range (J.1.orderEmbOfFin J.2) := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
        exact hrange
    have heq : J.1.orderEmbOfFin J.2 = partitionVecEmb hm v :=
      DFunLike.ext' (strictMono_fin_eq_of_image_eq (J.1.orderEmbOfFin J.2).strictMono
        (partitionVecEmb hm v).strictMono him)
    change N - m + i.1 - (J.1.orderEmbOfFin J.2 i).1 = v.1 i
    rw [heq, partitionVecEmb_apply_val]
    have hv := v.2.2 i
    omega

@[simp]
theorem subsetToPartitionVec_apply_val {N m : ℕ} (hm : m ≤ N) (J : SubsetOfCard N m) (i : Fin m) :
    (subsetToPartitionVec hm J).1 i = N - m + i.1 - (J.1.orderEmbOfFin J.2 i).1 := by
  simp only [subsetToPartitionVec]
  rfl

@[simp]
theorem subsetToPartitionVec_symm_apply_val {N m : ℕ} (hm : m ≤ N) (v : PartitionVec N m) :
    ((subsetToPartitionVec hm).symm v).1 = Finset.univ.image (partitionVecEmb hm v) := by
  simp only [subsetToPartitionVec]
  rfl

theorem orderEmbOfFin_subsetToPartitionVec_symm {N m : ℕ} (hm : m ≤ N) (v : PartitionVec N m) :
    ((subsetToPartitionVec hm).symm v).1.orderEmbOfFin ((subsetToPartitionVec hm).symm v).2 =
      partitionVecEmb hm v := by
  apply DFunLike.ext'
  apply strictMono_fin_eq_of_image_eq
    (((subsetToPartitionVec hm).symm v).1.orderEmbOfFin
      ((subsetToPartitionVec hm).symm v).2).strictMono
    (partitionVecEmb hm v).strictMono
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    have hmem : (((subsetToPartitionVec hm).symm v).1.orderEmbOfFin
        ((subsetToPartitionVec hm).symm v).2 k) ∈ Finset.univ.image (partitionVecEmb hm v) :=
      subsetToPartitionVec_symm_apply_val hm v ▸
        Finset.orderEmbOfFin_mem ((subsetToPartitionVec hm).symm v).1
          ((subsetToPartitionVec hm).symm v).2 k
    simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hmem
  · rintro ⟨k, rfl⟩
    have hmem : partitionVecEmb hm v k ∈ ((subsetToPartitionVec hm).symm v).1 := by
      rw [subsetToPartitionVec_symm_apply_val]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have hrange : partitionVecEmb hm v k ∈
        Set.range (((subsetToPartitionVec hm).symm v).1.orderEmbOfFin
          ((subsetToPartitionVec hm).symm v).2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hmem
    exact hrange

/-! ### Ground configuration and tail-gap lower bound -/

/-- The ground partition vector $\mathbf{0} = (0, \dots, 0) \in \mathrm{PartitionVec}(N, m)$. -/
def groundPartitionVec (N m : ℕ) : PartitionVec N m :=
  ⟨fun _ ↦ 0, antitone_const, fun _ ↦ Nat.zero_le _⟩

/-- Definitional unfolding of `groundPartitionVec`. -/
theorem groundPartitionVec_def (N m : ℕ) :
    groundPartitionVec N m = ⟨fun _ ↦ 0, antitone_const, fun _ ↦ Nat.zero_le _⟩ := by
  dsimp only [groundPartitionVec]

@[simp]
theorem groundPartitionVec_apply_val (N m : ℕ) (i : Fin m) :
    (groundPartitionVec N m).1 i = 0 := by
  dsimp only [groundPartitionVec]

/-- The ground subset $J_{\mathbf{0}}$ corresponding to
$\mathbf{0} \in \mathrm{PartitionVec}(N, m)$. -/
def groundSubset {N m : ℕ} (hm : m ≤ N) : SubsetOfCard N m :=
  (subsetToPartitionVec hm).symm (groundPartitionVec N m)

/-- Definitional unfolding of `groundSubset`. -/
theorem groundSubset_def {N m : ℕ} (hm : m ≤ N) :
    groundSubset hm = (subsetToPartitionVec hm).symm (groundPartitionVec N m) := by
  dsimp only [groundSubset]

/-- The ground subset $J_{\mathbf{0}}$ consists precisely of the top $m$ indices
$\{N - m, \dots, N - 1\}$. -/
theorem groundSubset_val_eq_filter {N m : ℕ} (hm : m ≤ N) :
    (groundSubset hm).1 = Finset.univ.filter (fun k : Fin N ↦ N - m ≤ k.1) := by
  rw [groundSubset_def, subsetToPartitionVec_symm_apply_val]
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨i, rfl⟩
    rw [partitionVecEmb_apply_val, groundPartitionVec_apply_val]
    omega
  · intro hk
    refine ⟨⟨k.1 - (N - m), by have := k.2; omega⟩, ?_⟩
    ext
    rw [partitionVecEmb_apply_val, groundPartitionVec_apply_val]
    dsimp only
    omega

/-- If $v_k = 0$, then every index $y \ge N - m + k$ lies in $J_v$. -/
theorem mem_subset_of_partitionVec_eq_zero {N m : ℕ} (hm : m ≤ N) (v : PartitionVec N m)
    {k : Fin m} (hvk : v.1 k = 0) {y : Fin N} (hy : N - m + k.1 ≤ y.1) :
    y ∈ ((subsetToPartitionVec hm).symm v).1 := by
  let J : Finset (Fin N) := ((subsetToPartitionVec hm).symm v).1
  let sLow : Finset (Fin N) := Finset.univ.filter (fun z : Fin N ↦ z.1 < N - m + k.1)
  let sHigh : Finset (Fin N) := Finset.univ.filter (fun z : Fin N ↦ N - m + k.1 ≤ z.1)
  have hpart : (J ∩ sLow).card + (J ∩ sHigh).card = J.card := by
    have hunion : J ∩ sLow ∪ J ∩ sHigh = J := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        sLow, sHigh]
      rcases Nat.lt_or_ge z.1 (N - m + k.1) with hlt | hge
      · simp [hlt]
      · simp [hge, Nat.not_lt_of_ge hge]
    have hdisj : Disjoint (J ∩ sLow) (J ∩ sHigh) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, sLow, sHigh]
        at hz1 hz2
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hJcard : J.card = m := ((subsetToPartitionVec hm).symm v).2
  rw [hJcard] at hpart
  have hlow_card : (J ∩ sLow).card ≤ k.1 := by
    let fLow : Fin k.1 → Fin N := fun j ↦ partitionVecEmb hm v ⟨j.1, lt_trans j.2 k.2⟩
    have hsub : J ∩ sLow ⊆ Finset.univ.image fLow := by
      intro z hz
      obtain ⟨hzJ, hzs⟩ := Finset.mem_inter.mp hz
      dsimp only [J] at hzJ
      rw [subsetToPartitionVec_symm_apply_val] at hzJ
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzJ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, partitionVecEmb_apply_val,
        sLow] at hzs
      have hjk : j.1 < k.1 := by
        by_contra hge
        push Not at hge
        have hanti : v.1 j ≤ v.1 k := v.2.1 (Fin.le_def.mpr hge)
        rw [hvk] at hanti
        have hvj0 : v.1 j = 0 := Nat.eq_zero_of_le_zero hanti
        omega
      exact Finset.mem_image.mpr ⟨⟨j.1, hjk⟩, Finset.mem_univ _, rfl⟩
    calc
      (J ∩ sLow).card ≤ (Finset.univ.image fLow).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin k.1)).card := Finset.card_image_le
      _ = k.1 := Finset.card_fin k.1
  have hhigh_card : sHigh.card = m - k.1 := by
    have hbij : Finset.univ.image (fun j : Fin (m - k.1) ↦
        (⟨N - m + k.1 + j.1, by have := j.2; have := k.2; omega⟩ : Fin N)) = sHigh := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, sHigh]
      constructor
      · rintro ⟨j, hz_eq⟩
        rw [← hz_eq]
        simp only
        omega
      · intro hz
        have hzN : z.1 < N := z.2
        have hNm : N - m + m = N := Nat.sub_add_cancel hm
        refine ⟨⟨z.1 - (N - m + k.1), by omega⟩, ?_⟩
        ext
        simp only
        omega
    rw [← hbij, Finset.card_image_of_injective, Finset.card_fin]
    intro j₁ j₂ h
    have h1 := Fin.mk.inj h
    exact Fin.ext (by omega)
  have hJhigh_eq : J ∩ sHigh = sHigh := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    have hsum1 : m - k.1 + k.1 ≤ (J ∩ sHigh).card + k.1 := by
      calc
        m - k.1 + k.1 = m := Nat.sub_add_cancel (le_of_lt k.2)
        _ = (J ∩ sLow).card + (J ∩ sHigh).card := hpart.symm
        _ ≤ k.1 + (J ∩ sHigh).card := Nat.add_le_add_right hlow_card _
        _ = (J ∩ sHigh).card + k.1 := Nat.add_comm _ _
    rw [hhigh_card]
    exact Nat.le_of_add_le_add_right hsum1
  have hy_mem : y ∈ sHigh := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sHigh]
    exact hy
  rw [← hJhigh_eq] at hy_mem
  exact (Finset.mem_inter.mp hy_mem).1

/-- If there exists $y \notin J_v$ with $y \ge N - m + D$ (for $D \le m$), then $v_k \ge 1$ for
all $k < D$ and consequently $\sum_{k=0}^{m-1} v_k \ge D$. -/
theorem le_sum_of_not_mem_subset {N m D : ℕ} (hm : m ≤ N) (hDm : D ≤ m)
    (v : PartitionVec N m) {y : Fin N} (hy_not : y ∉ ((subsetToPartitionVec hm).symm v).1)
    (hy_ge : N - m + D ≤ y.1) :
    D ≤ ∑ k : Fin m, v.1 k := by
  let sD : Finset (Fin m) := Finset.univ.filter (fun k : Fin m ↦ k.1 < D)
  have hsD_card : sD.card = D := by
    have hbij : Finset.univ.image
        (fun j : Fin D ↦ (⟨j.1, lt_of_lt_of_le j.2 hDm⟩ : Fin m)) = sD := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, sD]
      constructor
      · rintro ⟨j, rfl⟩
        exact j.2
      · intro hk
        exact ⟨⟨k.1, hk⟩, rfl⟩
    rw [← hbij, Finset.card_image_of_injective, Finset.card_fin]
    intro j₁ j₂ h
    exact Fin.ext (Fin.mk.inj h)
  have h1 : ∀ k ∈ sD, 1 ≤ v.1 k := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sD] at hk
    by_contra hzero
    push Not at hzero
    have hv0 : v.1 k = 0 := Nat.lt_one_iff.mp hzero
    exact hy_not (mem_subset_of_partitionVec_eq_zero hm v hv0 (by omega))
  calc
    D = ∑ _k ∈ sD, 1 := by simp [hsD_card]
    _ ≤ ∑ k ∈ sD, v.1 k := Finset.sum_le_sum h1
    _ ≤ ∑ k : Fin m, v.1 k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)

/-! ### Integer partition embedding and enumeration bounds -/

/-- Map a partition vector $v \in \mathrm{PartitionVec}(N, m)$ with $\sum_i v_i = l$ to the
corresponding integer partition in `Nat.Partition l` formed by its positive entries. -/
def partitionVecToNatPartition {N m l : ℕ} (v : PartitionVec N m)
    (hl : ∑ i : Fin m, v.1 i = l) : Nat.Partition l :=
  Nat.Partition.ofSums l (Multiset.ofList (List.ofFn v.1)) (by
    rw [Multiset.sum_coe, List.sum_ofFn]
    exact hl)

@[simp]
theorem partitionVecToNatPartition_parts_count {N m l : ℕ} (v : PartitionVec N m)
    (hl : ∑ i : Fin m, v.1 i = l) {x : ℕ} (hx : x ≠ 0) :
    (partitionVecToNatPartition v hl).parts.count x = (List.ofFn v.1).count x := by
  rw [partitionVecToNatPartition, Nat.Partition.count_ofSums_of_ne_zero _ hx, Multiset.coe_count]

@[simp]
theorem partitionVecToNatPartition_parts_count_zero {N m l : ℕ} (v : PartitionVec N m)
    (hl : ∑ i : Fin m, v.1 i = l) :
    (partitionVecToNatPartition v hl).parts.count 0 = 0 := by
  rw [partitionVecToNatPartition, Nat.Partition.count_ofSums_zero]

private theorem multiset_filter_pos_eq_of_count_eq {s₁ s₂ : Multiset ℕ}
    (h : ∀ x : ℕ, x ≠ 0 → s₁.count x = s₂.count x) :
    s₁.filter (0 < ·) = s₂.filter (0 < ·) := by
  ext x
  by_cases hx : x = 0
  · subst hx
    simp
  · simp [Multiset.count_filter, h x hx]

private theorem card_fin_filter_eq_length_filter_ofFn {m : ℕ} (f : Fin m → ℕ) (x : ℕ) :
    (Finset.univ.filter (fun i : Fin m ↦ x ≤ f i)).card =
      ((List.ofFn f).filter (fun y ↦ decide (x ≤ y))).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.filter_cons, Finset.card_filter, Fin.sum_univ_succ]
    simp only [Finset.card_filter] at ih
    by_cases h0 : x ≤ f 0
    · simp [h0, ih, Nat.add_comm]
    · simp [h0, ih]

private theorem card_filter_le_eq_of_antitone_count_eq {m : ℕ} {a b : Fin m → ℕ}
    (hcount : ∀ y : ℕ, y ≠ 0 → (List.ofFn a).count y = (List.ofFn b).count y)
    {x : ℕ} (hx : 0 < x) :
    (Finset.univ.filter (fun i : Fin m ↦ x ≤ a i)).card =
      (Finset.univ.filter (fun i : Fin m ↦ x ≤ b i)).card := by
  have hms : (Multiset.ofList (List.ofFn a)).filter (0 < ·) =
      (Multiset.ofList (List.ofFn b)).filter (0 < ·) :=
    multiset_filter_pos_eq_of_count_eq (fun y hy ↦ by
      simpa only [Multiset.coe_count] using hcount y hy)
  have hms_x : (Multiset.ofList (List.ofFn a)).filter (x ≤ ·) =
      (Multiset.ofList (List.ofFn b)).filter (x ≤ ·) := by
    have ha_eq : ((Multiset.ofList (List.ofFn a)).filter (0 < ·)).filter (x ≤ ·) =
        (Multiset.ofList (List.ofFn a)).filter (x ≤ ·) := by
      rw [Multiset.filter_filter]
      exact Multiset.filter_congr (fun y _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_of_lt_of_le hx h⟩⟩)
    have hb_eq : ((Multiset.ofList (List.ofFn b)).filter (0 < ·)).filter (x ≤ ·) =
        (Multiset.ofList (List.ofFn b)).filter (x ≤ ·) := by
      rw [Multiset.filter_filter]
      exact Multiset.filter_congr (fun y _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_of_lt_of_le hx h⟩⟩)
    rw [← ha_eq, ← hb_eq, hms]
  have hfilt_a : ((List.ofFn a).filter (fun y ↦ decide (x ≤ y)) : Multiset ℕ) =
      (Multiset.ofList (List.ofFn a)).filter (x ≤ ·) := by
    rw [Multiset.filter_coe]
  have hfilt_b : ((List.ofFn b).filter (fun y ↦ decide (x ≤ y)) : Multiset ℕ) =
      (Multiset.ofList (List.ofFn b)).filter (x ≤ ·) := by
    rw [Multiset.filter_coe]
  have hcard_a : (Finset.univ.filter (fun i : Fin m ↦ x ≤ a i)).card =
      ((Multiset.ofList (List.ofFn a)).filter (x ≤ ·)).card := by
    rw [← hfilt_a, Multiset.coe_card, card_fin_filter_eq_length_filter_ofFn]
  have hcard_b : (Finset.univ.filter (fun i : Fin m ↦ x ≤ b i)).card =
      ((Multiset.ofList (List.ofFn b)).filter (x ≤ ·)).card := by
    rw [← hfilt_b, Multiset.coe_card, card_fin_filter_eq_length_filter_ofFn]
  rw [hcard_a, hcard_b, hms_x]

private theorem antitone_eq_of_count_ne_zero_eq {m : ℕ} {a b : Fin m → ℕ}
    (ha : Antitone a) (hb : Antitone b)
    (hcount : ∀ y : ℕ, y ≠ 0 → (List.ofFn a).count y = (List.ofFn b).count y) :
    a = b := by
  by_contra hne
  have hex : ∃ i : Fin m, a i ≠ b i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  wlog hlt : a i < b i generalizing a b
  · exact this hb ha (fun y hy ↦ (hcount y hy).symm) (Ne.symm hne) hi.symm (by omega)
  let x := b i
  have hx : 0 < x := Nat.zero_lt_of_lt hlt
  have hsub_a : Finset.univ.filter (fun j : Fin m ↦ x ≤ a j) ⊆
      Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hge
    push Not at hge
    have hanti : a j ≤ a i := ha hge
    omega
  have hsub_b : Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ i.1) ⊆
      Finset.univ.filter (fun j : Fin m ↦ x ≤ b j) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hb hj
  have hcard_lt : (Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1)).card = i.1 := by
    have hbij : Finset.univ.image (fun k : Fin i.1 ↦ (⟨k.1, lt_trans k.2 i.2⟩ : Fin m)) =
        Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1) := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨k, rfl⟩
        exact k.2
      · intro hj
        exact ⟨⟨j.1, hj⟩, rfl⟩
    rw [← hbij, Finset.card_image_of_injective, Finset.card_fin]
    intro k₁ k₂ h
    exact Fin.ext (Fin.mk.inj h)
  have hcard_le : (Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ i.1)).card = i.1 + 1 := by
    have hbij : Finset.univ.image (fun k : Fin (i.1 + 1) ↦
        (⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_of_lt i.2)⟩ : Fin m)) =
        Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ i.1) := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨k, rfl⟩
        exact Nat.le_of_lt_succ k.2
      · intro hj
        exact ⟨⟨j.1, Nat.lt_succ_of_le hj⟩, rfl⟩
    rw [← hbij, Finset.card_image_of_injective, Finset.card_fin]
    intro k₁ k₂ h
    exact Fin.ext (Fin.mk.inj h)
  have h1 : (Finset.univ.filter (fun j : Fin m ↦ x ≤ a j)).card ≤ i.1 :=
    hcard_lt ▸ Finset.card_le_card hsub_a
  have h2 : i.1 + 1 ≤ (Finset.univ.filter (fun j : Fin m ↦ x ≤ b j)).card :=
    hcard_le ▸ Finset.card_le_card hsub_b
  have heq := card_filter_le_eq_of_antitone_count_eq hcount hx
  omega

/-- The map `partitionVecToNatPartition` is injective on vectors of fixed sum $l$. -/
theorem partitionVecToNatPartition_injective {N m l : ℕ} {v₁ v₂ : PartitionVec N m}
    (h₁ : ∑ i : Fin m, v₁.1 i = l) (h₂ : ∑ i : Fin m, v₂.1 i = l)
    (heq : partitionVecToNatPartition v₁ h₁ = partitionVecToNatPartition v₂ h₂) :
    v₁ = v₂ := by
  apply PartitionVec.ext
  apply antitone_eq_of_count_ne_zero_eq v₁.2.1 v₂.2.1
  intro y hy
  have hc₁ := partitionVecToNatPartition_parts_count v₁ h₁ hy
  have hc₂ := partitionVecToNatPartition_parts_count v₂ h₂ hy
  rw [← hc₁, ← hc₂, heq]

/-- For all $N, m, l \in \mathbb{N}$, the number of partition vectors
$v \in \mathrm{PartitionVec}(N, m)$ with $\sum_i v_i = l$ is at most the partition number $p(l)$.
-/
theorem card_partitionVec_sum_le (N m l : ℕ) :
    Fintype.card {v : PartitionVec N m // ∑ i : Fin m, v.1 i = l} ≤
      Fintype.card (Nat.Partition l) := by
  refine Fintype.card_le_of_injective (fun v ↦ partitionVecToNatPartition v.1 v.2) ?_
  intro v₁ v₂ h
  exact Subtype.ext (partitionVecToNatPartition_injective v₁.2 v₂.2 h)

/-- When $l \le m$ and $l \le N - m$, every integer partition of $l$ arises from a unique
partition vector in $\mathrm{PartitionVec}(N, m)$, so the count equals $p(l)$. -/
theorem card_partitionVec_sum_eq {N m l : ℕ} (hlm : l ≤ m) (hln : l ≤ N - m) :
    Fintype.card {v : PartitionVec N m // ∑ i : Fin m, v.1 i = l} =
      Fintype.card (Nat.Partition l) := by
  apply le_antisymm (card_partitionVec_sum_le N m l)
  refine Fintype.card_le_of_surjective (fun v ↦ partitionVecToNatPartition v.1 v.2) ?_
  intro p
  let L : List ℕ := p.parts.sort (· ≥ ·)
  have hL_coe : (L : Multiset ℕ) = p.parts := Multiset.sort_eq p.parts (· ≥ ·)
  have hL_pair : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.parts (· ≥ ·)
  have hL_sum : L.sum = l := by
    rw [← Multiset.sum_coe, hL_coe, p.parts_sum]
  have hL_len_le_sum : L.length ≤ L.sum := by
    have h1 : ∀ x ∈ L, 1 ≤ x := by
      intro x hx
      have hx' : x ∈ p.parts := hL_coe ▸ Multiset.mem_coe.mpr hx
      exact p.parts_pos hx'
    calc
      L.length = (L.map (fun _ ↦ 1)).sum := by simp
      _ ≤ (L.map id).sum := List.sum_le_sum h1
      _ = L.sum := by simp
  have hL_len : L.length ≤ m := le_trans hL_len_le_sum (hL_sum ▸ hlm)
  let vf : Fin m → ℕ := fun i ↦ if h : i.1 < L.length then L[i.1] else 0
  have hvf_anti : Antitone vf := by
    intro i j hij
    simp only [Fin.le_def] at hij
    by_cases hj : j.1 < L.length
    · have hi : i.1 < L.length := lt_of_le_of_lt hij hj
      simp only [vf, hi, hj, ↓reduceDIte]
      exact List.Pairwise.rel_get_of_le hL_pair hij
    · simp only [vf, hj, ↓reduceDIte]
      exact Nat.zero_le _
  have hvf_le : ∀ i : Fin m, vf i ≤ N - m := by
    intro i
    by_cases hi : i.1 < L.length
    · simp only [vf, hi, ↓reduceDIte]
      have hx_mem : L[i.1] ∈ p.parts := hL_coe ▸ Multiset.mem_coe.mpr (List.getElem_mem hi)
      exact le_trans (Nat.Partition.le_of_mem_parts hx_mem) hln
    · simp only [vf, hi, ↓reduceDIte]
      exact Nat.zero_le _
  have hofFn : List.ofFn vf = L ++ List.replicate (m - L.length) 0 := by
    apply List.ext_getElem
    · simp [hL_len]
    · intro k hk1 hk2
      simp only [List.length_ofFn] at hk1
      simp only [List.getElem_ofFn, vf]
      by_cases hkL : k < L.length
      · simp only [hkL, ↓reduceDIte, List.getElem_append_left]
      · have hk_ge : L.length ≤ k := Nat.le_of_not_lt hkL
        simp only [hkL, ↓reduceDIte, List.getElem_append_right hk_ge, List.getElem_replicate]
  have hvf_sum : ∑ i : Fin m, vf i = l := by
    rw [← List.sum_ofFn, hofFn, List.sum_append, List.sum_replicate, smul_eq_mul, mul_zero,
      add_zero, hL_sum]
  let v : PartitionVec N m := ⟨vf, hvf_anti, hvf_le⟩
  refine ⟨⟨v, hvf_sum⟩, ?_⟩
  apply Nat.Partition.ext
  ext x
  by_cases hx : x = 0
  · subst hx
    rw [partitionVecToNatPartition_parts_count_zero]
    symm
    rw [Multiset.count_eq_zero]
    intro h0
    exact Nat.lt_irrefl 0 (p.parts_pos h0)
  · rw [partitionVecToNatPartition_parts_count v hvf_sum hx]
    change (List.ofFn vf).count x = p.parts.count x
    rw [hofFn, List.count_append, List.count_replicate]
    simp [Ne.symm hx, ← Multiset.coe_count, hL_coe]

/-! ### Determinantal mixture weights and exact ratio formula -/

/-- The unnormalized mixture probability weight $\tilde{P}_J$ of a subset
$J \subseteq \{0, \dots, N-1\}$:
$$\tilde{P}_J = \prod_{k \in J} Q(k+1, NR^2) \prod_{k \notin J} (1 - Q(k+1, NR^2)).$$ -/
noncomputable def subsetWeight (N : ℕ) (R : ℝ) (J : Finset (Fin N)) : ℝ :=
  (∏ k ∈ J, Real.regularizedUpperGamma (k.1 + 1) (N * R ^ 2)) *
    (∏ k ∈ Finset.univ \ J, (1 - Real.regularizedUpperGamma (k.1 + 1) (N * R ^ 2)))

/-- Definitional unfolding of `subsetWeight`. -/
theorem subsetWeight_def (N : ℕ) (R : ℝ) (J : Finset (Fin N)) :
    subsetWeight N R J =
      (∏ k ∈ J, Real.regularizedUpperGamma (k.1 + 1) (N * R ^ 2)) *
        (∏ k ∈ Finset.univ \ J, (1 - Real.regularizedUpperGamma (k.1 + 1) (N * R ^ 2))) := by
  dsimp only [subsetWeight]

/-- The conditioned mixture probability weight $P_J = \tilde{P}_J / \sum_{\#I = m} \tilde{P}_I$
on subsets $J \subseteq \{0, \dots, N-1\}$ of cardinality $m$. -/
noncomputable def condSubsetWeight (N m : ℕ) (R : ℝ) (J : SubsetOfCard N m) : ℝ :=
  subsetWeight N R J.1 / ∑ I : SubsetOfCard N m, subsetWeight N R I.1

/-- Definitional unfolding of `condSubsetWeight`. -/
theorem condSubsetWeight_def (N m : ℕ) (R : ℝ) (J : SubsetOfCard N m) :
    condSubsetWeight N m R J =
      subsetWeight N R J.1 / ∑ I : SubsetOfCard N m, subsetWeight N R I.1 := by
  dsimp only [condSubsetWeight]

/-- For $N > 0$ and $R > 0$, every subset weight $\tilde{P}_J$ is strictly positive. -/
theorem subsetWeight_pos {N : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R) (J : Finset (Fin N)) :
    0 < subsetWeight N R J := by
  rw [subsetWeight_def]
  apply mul_pos
  · apply Finset.prod_pos
    intro k _
    exact Real.regularizedUpperGamma_pos (by positivity) (N * R ^ 2)
  · apply Finset.prod_pos
    intro k _
    have hlt : Real.regularizedUpperGamma (k.1 + 1) (N * R ^ 2) < 1 :=
      Real.regularizedUpperGamma_lt_one (by positivity) (by positivity)
    linarith

/-- For $m \le N$, $N > 0$, and $R > 0$, the normalizing partition sum $\sum_{\#I = m} \tilde{P}_I$
is strictly positive. -/
theorem sum_subsetWeight_card_pos {N m : ℕ} (hm : m ≤ N) (hN : 0 < N) {R : ℝ} (hR : 0 < R) :
    0 < ∑ I : SubsetOfCard N m, subsetWeight N R I.1 := by
  have : Nonempty (SubsetOfCard N m) := ⟨groundSubset hm⟩
  exact Finset.sum_pos (fun I _ ↦ subsetWeight_pos hN hR I.1) Finset.univ_nonempty

/-- For $m \le N$, $N > 0$, and $R > 0$, the conditioned weights $P_J$ sum to $1$. -/
theorem sum_condSubsetWeight_eq_one {N m : ℕ} (hm : m ≤ N) (hN : 0 < N) {R : ℝ} (hR : 0 < R) :
    ∑ J : SubsetOfCard N m, condSubsetWeight N m R J = 1 := by
  simp only [condSubsetWeight_def, ← Finset.sum_div]
  exact div_self (sum_subsetWeight_card_pos hm hN hR).ne'

private theorem subsetWeight_eq_prod_univ_mul_prod_odds {N : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R)
    (J : Finset (Fin N)) :
    subsetWeight N R J =
      (∏ k : Fin N, (1 - Real.regularizedUpperGamma (k.1 + 1) (N * R ^ 2))) *
        (∏ k ∈ J, Real.regularizedUpperGamma (k.1 + 1) (N * R ^ 2) /
          (1 - Real.regularizedUpperGamma (k.1 + 1) (N * R ^ 2))) := by
  let q : Fin N → ℝ := fun k ↦ Real.regularizedUpperGamma (k.1 + 1) (N * R ^ 2)
  have hq_ne : ∀ k : Fin N, 1 - q k ≠ 0 := by
    intro k
    have hlt : q k < 1 := Real.regularizedUpperGamma_lt_one (by positivity) (by positivity)
    linarith
  have hsplit : (∏ k : Fin N, (1 - q k)) =
      (∏ k ∈ J, (1 - q k)) * (∏ k ∈ Finset.univ \ J, (1 - q k)) := by
    rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ J)]
  have hJ_ne : (∏ k ∈ J, (1 - q k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ ↦ hq_ne k)
  rw [subsetWeight_def]
  change (∏ k ∈ J, q k) * (∏ k ∈ Finset.univ \ J, (1 - q k)) =
    (∏ k : Fin N, (1 - q k)) * (∏ k ∈ J, q k / (1 - q k))
  rw [Finset.prod_div_distrib, hsplit]
  field_simp [hJ_ne]

/-- Exact likelihood-ratio formula (Equation (2.9) of `arXiv:2511.12654`):
$$\frac{\tilde{P}_{J_v}}{\tilde{P}_{J_{\mathbf{0}}}} = \prod_{k=0}^{m-1}
\frac{Q(N - m + k + 1 - v_k, NR^2)}{Q(N - m + k + 1, NR^2)} \cdot
\frac{1 - Q(N - m + k + 1, NR^2)}{1 - Q(N - m + k + 1 - v_k, NR^2)}.$$ -/
theorem subsetWeight_ratio_eq_prod {N m : ℕ} (hm : m ≤ N) (hN : 0 < N) {R : ℝ} (hR : 0 < R)
    (v : PartitionVec N m) :
    subsetWeight N R ((subsetToPartitionVec hm).symm v).1 /
      subsetWeight N R (groundSubset hm).1 =
    ∏ k : Fin m,
      (Real.regularizedUpperGamma ((N - m + k.1 + 1 - v.1 k : ℕ) : ℝ) (N * R ^ 2) /
        Real.regularizedUpperGamma ((N - m + k.1 + 1 : ℕ) : ℝ) (N * R ^ 2)) *
      ((1 - Real.regularizedUpperGamma ((N - m + k.1 + 1 : ℕ) : ℝ) (N * R ^ 2)) /
        (1 - Real.regularizedUpperGamma ((N - m + k.1 + 1 - v.1 k : ℕ) : ℝ) (N * R ^ 2))) := by
  let q : Fin N → ℝ := fun j ↦ Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2)
  let r : Fin N → ℝ := fun j ↦ q j / (1 - q j)
  have h1q_ne : ∀ j : Fin N, 1 - q j ≠ 0 := by
    intro j
    have hlt : q j < 1 := Real.regularizedUpperGamma_lt_one (by positivity) (by positivity)
    linarith
  have hZ_ne : (∏ j : Fin N, (1 - q j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ ↦ h1q_ne j)
  have hnum : subsetWeight N R ((subsetToPartitionVec hm).symm v).1 =
      (∏ j : Fin N, (1 - q j)) * (∏ k : Fin m, r (partitionVecEmb hm v k)) := by
    rw [subsetWeight_eq_prod_univ_mul_prod_odds hN hR, subsetToPartitionVec_symm_apply_val,
      Finset.prod_image (fun a _ b _ h ↦ (partitionVecEmb hm v).injective h)]
  have hden : subsetWeight N R (groundSubset hm).1 =
      (∏ j : Fin N, (1 - q j)) *
        (∏ k : Fin m, r (partitionVecEmb hm (groundPartitionVec N m) k)) := by
    rw [groundSubset_def, subsetWeight_eq_prod_univ_mul_prod_odds hN hR,
      subsetToPartitionVec_symm_apply_val,
      Finset.prod_image (fun a _ b _ h ↦ (partitionVecEmb hm (groundPartitionVec N m)).injective h)]
  rw [hnum, hden, mul_div_mul_left _ _ hZ_ne, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hvk : v.1 k ≤ N - m := v.2.2 k
  have harg_v : ((partitionVecEmb hm v k).1 : ℝ) + 1 =
      ((N - m + k.1 + 1 - v.1 k : ℕ) : ℝ) := by
    rw [← Nat.cast_add_one, partitionVecEmb_apply_val]
    exact congrArg Nat.cast (by omega)
  have harg_0 : ((partitionVecEmb hm (groundPartitionVec N m) k).1 : ℝ) + 1 =
      ((N - m + k.1 + 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_add_one, partitionVecEmb_apply_val, groundPartitionVec_apply_val]
    exact congrArg Nat.cast (by omega)
  have hs0_pos : (0 : ℝ) < ((N - m + k.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsv_pos : (0 : ℝ) < ((N - m + k.1 + 1 - v.1 k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq0_ne : Real.regularizedUpperGamma ((N - m + k.1 + 1 : ℕ) : ℝ) (N * R ^ 2) ≠ 0 :=
    (Real.regularizedUpperGamma_pos hs0_pos (N * R ^ 2)).ne'
  have h1qv_ne :
      1 - Real.regularizedUpperGamma ((N - m + k.1 + 1 - v.1 k : ℕ) : ℝ) (N * R ^ 2) ≠ 0 := by
    have hlt : Real.regularizedUpperGamma ((N - m + k.1 + 1 - v.1 k : ℕ) : ℝ) (N * R ^ 2) < 1 :=
      Real.regularizedUpperGamma_lt_one hsv_pos (by positivity)
    linarith
  dsimp only [r, q]
  rw [harg_v, harg_0]
  field_simp [hq0_ne, h1qv_ne]

/-- The conditioned probability ratio $P_v / P_{\mathbf{0}}$ equals the unnormalized ratio
$\tilde{P}_v / \tilde{P}_{\mathbf{0}}$. -/
theorem condSubsetWeight_ratio_eq_subsetWeight_ratio {N m : ℕ} (hm : m ≤ N) (hN : 0 < N)
    {R : ℝ} (hR : 0 < R) (J₁ J₂ : SubsetOfCard N m) :
    condSubsetWeight N m R J₁ / condSubsetWeight N m R J₂ =
      subsetWeight N R J₁.1 / subsetWeight N R J₂.1 := by
  have hZ_ne : (∑ I : SubsetOfCard N m, subsetWeight N R I.1) ≠ 0 :=
    (sum_subsetWeight_card_pos hm hN hR).ne'
  simp only [condSubsetWeight_def]
  exact div_div_div_cancel_right₀ hZ_ne _ _

end

end Papers.arxiv_2511_12654

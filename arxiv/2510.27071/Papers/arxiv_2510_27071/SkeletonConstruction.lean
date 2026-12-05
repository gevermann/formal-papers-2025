module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengming Xu, Mengmeng LI, "Multilevel
   constructions of constant dimension codes based on one-factorization of complete graphs",
   arXiv:2510.27071 (v1), https://arxiv.org/abs/2510.27071v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2510_27071.MultilevelPending
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
/-!
# Identifying Vector Skeletons, Quasi-Pending Block Diagrams, and Theorem 3.1
Formalizes Section 3.1 (lines 386–505), the Ferrers diagram structure of Section 3.2 (lines 496–505
and 689–760), and Theorem 3.1 of Xu and Li (`arXiv:2510.27071v1`).
-/
@[expose] public section
open scoped Matrix
namespace Papers.arxiv_2510_27071
variable {F : Type*} [Field F] {n m t s c : ℕ}
/-! ### 1. Order Embedding, Column Height, and Quasi-Pending Block Helpers -/
private lemma card_filter_lt {a b : ℕ} (h : a ≤ b) :
    (Finset.univ.filter (fun j : Fin b ↦ j.val < a)).card = a := by
  have heq : Finset.univ.filter (fun j : Fin b ↦ j.val < a) = (Finset.univ : Finset (Fin a)).map
      ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt h⟩,
        fun _ _ hij ↦ Fin.ext (by simpa using congrArg Fin.val hij)⟩ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
private lemma card_filter_orderEmbOfFin_lt {m k : ℕ} (S : Finset (Fin m)) (hS : S.card = k)
    (x : Fin m) : (Finset.univ.filter (fun i : Fin k ↦ S.orderEmbOfFin hS i < x)).card =
      (S.filter (· < x)).card := by
  rw [← Finset.card_image_of_injective _ (S.orderEmbOfFin hS).injective]; congr 1; ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi, hy⟩ ↦ ⟨hy ▸ S.orderEmbOfFin_mem hS i, hy ▸ hi⟩, fun ⟨hyS, hylt⟩ ↦ ?_⟩
  rcases Finset.mem_image.mp ((S.image_orderEmbOfFin_univ hS).symm ▸ hyS) with ⟨i, _, rfl⟩
  exact ⟨i, hylt, rfl⟩
private lemma orderEmbOfFin_eq_iff {m k : ℕ} (S : Finset (Fin m)) (hS : S.card = k) (i : Fin k)
    (x : Fin m) : S.orderEmbOfFin hS i = x ↔ x ∈ S ∧ (S.filter (· < x)).card = i.val := by
  have hcard (j : Fin k) : (S.filter (· < S.orderEmbOfFin hS j)).card = j.val := by
    rw [← card_filter_orderEmbOfFin_lt S hS]; simp only [(S.orderEmbOfFin hS).lt_iff_lt,
      ← Finset.mem_Iio, Finset.filter_mem_eq_inter, Finset.univ_inter, Fin.card_Iio]
  refine ⟨fun h ↦ ⟨h ▸ S.orderEmbOfFin_mem hS i, h ▸ hcard i⟩, fun ⟨hxS, hxcard⟩ ↦ ?_⟩
  rcases Finset.mem_image.mp ((S.image_orderEmbOfFin_univ hS).symm ▸ hxS) with ⟨j, _, rfl⟩
  exact congrArg _ (Fin.ext ((hcard j).symm.trans hxcard).symm)
lemma colHeight_ferrersDiagramOfVec (v : Fin m → Fin 2) (c : Fin (m - binWeight v)) :
    (ferrersDiagramOfVec v).colHeight c =
      ((pivotFinset v).filter (· < nonPivotOrderEmb v c)).card :=
  card_filter_orderEmbOfFin_lt (pivotFinset v) rfl (nonPivotOrderEmb v c)
lemma pivotOrderEmb_eq_of_card_filter_lt {v : Fin m → Fin 2} (i : Fin (binWeight v)) (x : Fin m)
    (hv1 : v x = 1) (hpiv : ((pivotFinset v).filter (· < x)).card = i.val) :
    pivotOrderEmb v i = x :=
  (orderEmbOfFin_eq_iff (pivotFinset v) rfl i x).mpr ⟨(mem_pivotFinset_iff v x).mpr hv1, hpiv⟩
private lemma card_filter_pivot_add_nonPivot_lt (v : Fin m → Fin 2) (x : Fin m) :
    ((pivotFinset v).filter (· < x)).card + ((nonPivotFinset v).filter (· < x)).card = x.val := by
  rw [show (pivotFinset v).filter (· < x) = (Finset.Iio x).filter (· ∈ pivotFinset v) by
      ext y; simp [Finset.mem_Iio, and_comm],
    show (nonPivotFinset v).filter (· < x) = (Finset.Iio x).filter (· ∉ pivotFinset v) by
      ext y; simp [nonPivotFinset_def, Finset.mem_Iio, and_comm],
    Finset.card_filter_add_card_filter_not, Fin.card_Iio]
lemma nonPivotOrderEmb_and_colHeight_eq {v : Fin m → Fin 2} (c : Fin (m - binWeight v)) (h : ℕ)
    (hlt : c.val + h < m) (hv0 : v ⟨c.val + h, hlt⟩ = 0)
    (hpiv : ((pivotFinset v).filter (· < ⟨c.val + h, hlt⟩)).card = h) :
    nonPivotOrderEmb v c = ⟨c.val + h, hlt⟩ ∧ (ferrersDiagramOfVec v).colHeight c = h := by
  set x : Fin m := ⟨c.val + h, hlt⟩; have hpart := card_filter_pivot_add_nonPivot_lt v x
  have hnon : nonPivotOrderEmb v c = x := (orderEmbOfFin_eq_iff (nonPivotFinset v)
    (card_nonPivotFinset v) c x).mpr ⟨(mem_nonPivotFinset_iff v x).mpr
      ((fin2_eq_zero_iff_ne_one _).mp hv0), by change _ = c.val + h at hpart; omega⟩
  exact ⟨hnon, (colHeight_ferrersDiagramOfVec v c).trans (hnon ▸ hpiv)⟩
lemma colHeight_add_val_eq_nonPivotOrderEmb (v : Fin m → Fin 2) (c : Fin (m - binWeight v)) :
    (ferrersDiagramOfVec v).colHeight c + c.val = (nonPivotOrderEmb v c).val := by
  have hnon : ((nonPivotFinset v).filter (· < nonPivotOrderEmb v c)).card = c.val :=
    ((orderEmbOfFin_eq_iff (nonPivotFinset v) (card_nonPivotFinset v) c _).mp rfl).2
  rw [colHeight_ferrersDiagramOfVec, ← hnon, card_filter_pivot_add_nonPivot_lt]
private lemma binWeight_comp_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (v : Fin m₂ → Fin 2) :
    binWeight (v ∘ Fin.cast h) = binWeight v := by subst h; rfl
private lemma hammingDist_comp_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (u v : Fin m₂ → Fin 2) :
    hammingDist (u ∘ Fin.cast h) (v ∘ Fin.cast h) = hammingDist u v := by subst h; rfl
private lemma colHeight_ferrersDiagramOfVec_comp_cast {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (v : Fin m₂ → Fin 2) (c : Fin (m₁ - binWeight (v ∘ Fin.cast h))) :
    (ferrersDiagramOfVec (v ∘ Fin.cast h)).colHeight c =
      (ferrersDiagramOfVec v).colHeight (Fin.cast (by rw [binWeight_comp_cast, h]) c) := by
  subst h; rfl
namespace RectFerrersDiagram
/-- Subdiagram of `D : RectFerrersDiagram m n` obtained by deleting the leftmost `k` columns. -/
def dropLeftCols (k : ℕ) (D : RectFerrersDiagram m n) : RectFerrersDiagram m (n - k) where
  colHeight j := D.colHeight ⟨k + j.val, by omega⟩
  colHeight_le _ := D.colHeight_le _
  colHeight_mono _ _ h := D.colHeight_mono (Fin.le_def.mpr (by dsimp; omega))
@[simp] lemma colHeight_dropLeftCols (k : ℕ) (D : RectFerrersDiagram m n) (j : Fin (n - k)) :
    (D.dropLeftCols k).colHeight j = D.colHeight ⟨k + j.val, by omega⟩ := rfl
/-- Reindexes the dimensions of a `RectFerrersDiagram` along dimension equalities. -/
def castDim {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (D : RectFerrersDiagram m₁ n₁) :
    RectFerrersDiagram m₂ n₂ where
  colHeight j := D.colHeight (Fin.cast hn.symm j)
  colHeight_le j := hm ▸ D.colHeight_le (Fin.cast hn.symm j)
  colHeight_mono _ _ h := D.colHeight_mono h
@[simp] lemma colHeight_castDim {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (D : RectFerrersDiagram m₁ n₁) (j : Fin n₂) :
    (D.castDim hm hn).colHeight j = D.colHeight (Fin.cast hn.symm j) := rfl
/-- Shifts column indices by `k`, clamps column heights to `m'`, and pads out-of-range columns. -/
def clampShift (m' n' k : ℕ) (D : RectFerrersDiagram m n) : RectFerrersDiagram m' n' where
  colHeight c := if h : k + c.val < n then min m' (D.colHeight ⟨k + c.val, h⟩) else m'
  colHeight_le _ := by split_ifs <;> simp
  colHeight_mono a b hab := by
    have := Fin.le_def.mp hab; dsimp only; split_ifs with ha hb hb
    · exact min_le_min_left m' (D.colHeight_mono (Fin.le_def.mpr (by dsimp; omega)))
    · exact min_le_left _ _
    · omega
    · exact le_rfl
@[simp] lemma colHeight_clampShift (m' n' k : ℕ) (D : RectFerrersDiagram m n) (c : Fin n') :
    (D.clampShift m' n' k).colHeight c =
      if h : k + c.val < n then min m' (D.colHeight ⟨k + c.val, h⟩) else m' := rfl
/-- Criterion for `D.HasQuasiPendingBlock m₁ n₁` from height bounds on the first `n₁` columns. -/
lemma hasQuasiPendingBlock_of_colHeight_le {D : RectFerrersDiagram m n} {m₁ n₁ : ℕ} (hm₁ : m₁ < m)
    (hn₁ : n₁ < n) (hcol_le : ∀ c : Fin n, c.val < n₁ → D.colHeight c ≤ m₁)
    (hc₀ : ∃ c₀ : Fin n, c₀.val < n₁ ∧ m₁ ≤ D.colHeight c₀) : D.HasQuasiPendingBlock m₁ n₁ := by
  have hcard_ge (k : ℕ) (hk : k ≤ n) :
      (Finset.univ.filter (fun c : Fin n ↦ k ≤ c.val)).card = n - k := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun c : Fin n ↦ k ≤ c.val)
    rw [Finset.card_univ, Fintype.card_fin, show (Finset.univ.filter (fun c : Fin n ↦ ¬ k ≤ c.val))
      = Finset.univ.filter (fun c : Fin n ↦ c.val < k) by ext c; simp, card_filter_lt hk] at hpart
    omega
  have hw₁ : D.rowWidth ⟨m₁, hm₁⟩ ≤ n - n₁ := (Finset.card_le_card fun c hc ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, not_lt.mp fun hlt ↦ not_le_of_gt (Finset.mem_filter.mp hc).2
      (hcol_le c hlt)⟩).trans_eq (hcard_ge n₁ hn₁.le)
  refine ⟨hm₁, hn₁, fun _ ↦ ?_, hw₁⟩; rcases hc₀ with ⟨c₀, hc₀_lt, hc₀_ge⟩
  have hsub₂ : Finset.univ.filter (fun c : Fin n ↦ c₀.val ≤ c.val) ⊆
      Finset.univ.filter (fun c : Fin n ↦ m₁ - 1 < D.colHeight c) := fun c hc ↦ by
    have := D.colHeight_mono (Fin.le_def.mpr (Finset.mem_filter.mp hc).2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hw₂ : n - c₀.val ≤ D.rowWidth ⟨m₁ - 1, by omega⟩ :=
    (hcard_ge c₀.val c₀.isLt.le).symm.trans_le (Finset.card_le_card hsub₂)
  omega
end RectFerrersDiagram
/-! ### 2. Vector Extension $E_t(\nu)$ with Ratio $t$ -/
/-- Block-index projection $j \mapsto \lfloor j / t \rfloor \in \text{Fin } n$. -/
def finDiv (t : ℕ) (j : Fin (n * t)) : Fin n :=
  ⟨j.val / t, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero
    (by rintro rfl; exact Nat.not_lt_zero j.val (by simpa using j.isLt)))).mpr j.isLt⟩
private lemma finDiv_mul_add {k r : ℕ} (hk : k < n) (hr : r < t) :
    finDiv t ⟨k * t + r, by nlinarith⟩ = ⟨k, hk⟩ := by
  ext; dsimp [finDiv]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_zero_iff.mpr (Or.inr hr), zero_add]
private lemma card_filter_finDiv (t : ℕ) (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun j : Fin (n * t) ↦ p (finDiv t j))).card =
      t * (Finset.univ.filter p).card := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Nat.zero_mul]; exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun j _ ↦
      Nat.not_lt_zero j.val (by simpa using j.isLt))
  · rw [← show ((Finset.univ.filter p) ×ˢ (Finset.univ : Finset (Fin t))).card =
      t * (Finset.univ.filter p).card by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]]
    have hlt_mul (kr : Fin n × Fin t) : kr.1.val * t + kr.2.val < n * t :=
      lt_of_lt_of_le (Nat.add_lt_add_left kr.2.isLt _)
        ((by ring : kr.1.val * t + t = (kr.1.val + 1) * t) ▸ Nat.mul_le_mul_right t kr.1.isLt)
    refine (Finset.card_bij (fun (kr : Fin n × Fin t) _ ↦ (⟨kr.1.val * t + kr.2.val, hlt_mul kr⟩ :
        Fin (n * t))) (fun kr hkr ↦ ?_) (fun a _ b _ hab ↦ ?_) (fun j hj ↦ ?_)).symm
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        at hkr ⊢; rwa [finDiv_mul_add kr.1.isLt kr.2.isLt]
    · have hval : a.1.val * t + a.2.val = b.1.val * t + b.2.val := congrArg Fin.val hab
      have h1 : a.1 = b.1 := by
        have := congrArg (finDiv t) hab
        rwa [finDiv_mul_add a.1.isLt a.2.isLt, finDiv_mul_add b.1.isLt b.2.isLt] at this
      rw [h1] at hval; exact Prod.ext h1 (Fin.ext (Nat.add_left_cancel hval))
    · exact ⟨(finDiv t j, ⟨j.val % t, Nat.mod_lt _ ht⟩), by simpa using (Finset.mem_filter.mp hj).2,
        Fin.ext (by dsimp [finDiv]; exact Nat.div_add_mod' j.val t)⟩
/-- The extension $E_t(\nu) \in \mathbb{F}_2^{n t}$ of $\nu \in \mathbb{F}_2^n$ with ratio $t$
(Section 3.1, line 393): $(E_t(\nu))_j = \nu_{\lfloor j / t \rfloor}$. -/
def extendVec (t : ℕ) (v : Fin n → Fin 2) : Fin (n * t) → Fin 2 := fun j ↦ v (finDiv t j)
@[simp] lemma extendVec_mul_add {k r : ℕ} (hk : k < n) (hr : r < t) (v : Fin n → Fin 2) :
    extendVec t v ⟨k * t + r, by nlinarith⟩ = v ⟨k, hk⟩ := by
  dsimp [extendVec]; rw [finDiv_mul_add hk hr]
theorem extendVec_injective {t : ℕ} (ht : 0 < t) :
    Function.Injective (extendVec t : (Fin n → Fin 2) → (Fin (n * t) → Fin 2)) := by
  intro u v huv; funext ⟨k, hk⟩; have h := congr_fun huv ⟨k * t + 0, by nlinarith⟩
  rwa [extendVec_mul_add hk ht, extendVec_mul_add hk ht] at h
@[simp] theorem binWeight_extendVec (t : ℕ) (v : Fin n → Fin 2) :
    binWeight (extendVec t v) = t * binWeight v := card_filter_finDiv t (fun i ↦ v i = 1)
@[simp] theorem hammingDist_extendVec (t : ℕ) (u v : Fin n → Fin 2) :
    hammingDist (extendVec t u) (extendVec t v) = t * hammingDist u v :=
  card_filter_finDiv t (fun i ↦ u i ≠ v i)
/-- Inline example (Section 3.1, line 398): $E_3(10010) = (111\ 000\ 000\ 111\ 000)$. -/
theorem extendVec_example : extendVec 3 (![1, 0, 0, 1, 0] : Fin 5 → Fin 2) =
    ![1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0] := by funext j; fin_cases j <;> rfl
theorem nonPivotOrderEmb_and_colHeight_extendVec (t : ℕ) (v : Fin n → Fin 2)
    (c : Fin (n * t - binWeight (extendVec t v))) :
    let ht : 0 < t := Nat.pos_of_ne_zero
      (by rintro rfl; exact Nat.not_lt_zero c.val (by simpa using c.isLt))
    let c₀ : Fin (n - binWeight v) := ⟨c.val / t, (Nat.div_lt_iff_lt_mul ht).mpr
      (by rw [Nat.sub_mul, Nat.mul_comm (binWeight v), ← binWeight_extendVec]; exact c.isLt)⟩
    (nonPivotOrderEmb (extendVec t v) c).val = (nonPivotOrderEmb v c₀).val * t + c.val % t ∧
    (ferrersDiagramOfVec (extendVec t v)).colHeight c =
      t * (ferrersDiagramOfVec v).colHeight c₀ := by
  intro ht c₀; set x₀ := nonPivotOrderEmb v c₀; set h₀ := (ferrersDiagramOfVec v).colHeight c₀
  have hx₀_eq : x₀.val = h₀ + c.val / t := (colHeight_add_val_eq_nonPivotOrderEmb v c₀).symm
  have hmod_c := Nat.mod_lt c.val ht; have hc_eq := (Nat.div_add_mod' c.val t).symm
  have hcx : c.val + t * h₀ = x₀.val * t + c.val % t := by nlinarith
  have hlt : c.val + t * h₀ < n * t := by have := x₀.isLt; nlinarith
  have hv0 : extendVec t v ⟨c.val + t * h₀, hlt⟩ = 0 := by
    rw [show (⟨c.val + t * h₀, hlt⟩ : Fin (n * t)) = ⟨x₀.val * t + c.val % t, by omega⟩ from
      Fin.ext hcx, extendVec_mul_add x₀.isLt hmod_c]; exact apply_nonPivotOrderEmb v c₀
  have hpiv : ((pivotFinset (extendVec t v)).filter (· < ⟨c.val + t * h₀, hlt⟩)).card = t * h₀ := by
    rw [show (pivotFinset (extendVec t v)).filter (· < ⟨c.val + t * h₀, hlt⟩) = Finset.univ.filter
        (fun j : Fin (n * t) ↦ (fun i : Fin n ↦ v i = 1 ∧ i < x₀) (finDiv t j)) by
      ext j; simp only [Finset.mem_filter, mem_pivotFinset_iff, Finset.mem_univ, true_and,
        extendVec, Fin.lt_def]; refine ⟨fun ⟨hj1, hjlt⟩ ↦ ⟨hj1, ?_⟩, fun ⟨hj1, hjlt⟩ ↦ ⟨hj1, ?_⟩⟩
      · have hne : (finDiv t j).val ≠ x₀.val := fun h ↦ by
          have := (congrArg v (Fin.ext h)).symm.trans hj1
          rw [apply_nonPivotOrderEmb v c₀] at this; exact absurd this (by decide)
        have hlt1 : (finDiv t j).val < x₀.val + 1 :=
          (Nat.div_lt_iff_lt_mul ht).mpr (by change j.val < c.val + t * h₀ at hjlt; linarith)
        omega
      · exact lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul ht).mp hjlt)
          ((Nat.le_add_right _ _).trans hcx.symm.le),
      card_filter_finDiv t (fun i : Fin n ↦ v i = 1 ∧ i < x₀)]
    congr 1; dsimp [h₀]; rw [colHeight_ferrersDiagramOfVec v c₀]; congr 1; ext i; simp [x₀]
  have hres := nonPivotOrderEmb_and_colHeight_eq c (t * h₀) hlt hv0 hpiv
  exact ⟨(congrArg Fin.val hres.1).trans hcx, hres.2⟩
/-! ### 3. Extended Weight-2 Partition Classes $Q_i = E_t(P_i)$ -/
/-- Number of partition classes $s = n - 1$ (for even $n$) or $s = n$ (for odd $n$). -/
def numClasses (n : ℕ) : ℕ := if Even n then n - 1 else n
/-- Size $c = \lfloor n / 2 \rfloor$ of each partition class $P_i$. -/
def classSize (n : ℕ) : ℕ := n / 2
/-- Unified Lemma 2.15: partition of weight-2 vectors into `numClasses n`
classes. -/
theorem exists_weightTwoPartition (hn : 2 ≤ n) :
    ∃ P : Fin (numClasses n) → Finset (Fin n → Fin 2),
      IsWeightTwoPartition n (numClasses n) (classSize n) P := by
  by_cases heven : Even n
  · rw [show numClasses n = n - 1 by simp [numClasses, heven]]
    exact exists_isWeightTwoPartition_of_even hn heven
  · have hodd := Nat.not_even_iff_odd.mp heven
    rw [show numClasses n = n by simp [numClasses, heven],
      show classSize n = (n - 1) / 2 by dsimp [classSize]; rcases hodd with ⟨k, rfl⟩; omega]
    exact exists_isWeightTwoPartition_of_odd (by omega) hodd
lemma two_le_hammingDist_of_mem_weightTwoVectors {u v : Fin n → Fin 2}
    (hu : u ∈ weightTwoVectors n) (hv : v ∈ weightTwoVectors n) (hne : u ≠ v) :
    2 ≤ hammingDist u v := by
  have hd := hammingDist_add_two_mul_card_inter_pivotFinset u v
  have hwu := mem_weightTwoVectors_iff.mp hu; have hwv := mem_weightTwoVectors_iff.mp hv
  have hlt : (pivotFinset u ∩ pivotFinset v).card < 2 := by
    by_contra hge
    have heq_u := Finset.eq_of_subset_of_card_le (s := pivotFinset u ∩ pivotFinset v)
      (t := pivotFinset u) Finset.inter_subset_left (by change binWeight u ≤ _; omega)
    have heq_v := Finset.eq_of_subset_of_card_le (s := pivotFinset u ∩ pivotFinset v)
      (t := pivotFinset v) Finset.inter_subset_right (by change binWeight v ≤ _; omega)
    exact hne (binVec_ext_of_pivotFinset (heq_u.symm.trans heq_v))
  omega
variable {P : Fin s → Finset (Fin n → Fin 2)}
/-- The extended constant-weight class $Q_i = \{E_t(\nu) \mid \nu \in P_i\}$ (Section 3.1). -/
def extendedClass (t : ℕ) (P : Fin s → Finset (Fin n → Fin 2)) (i : Fin s) :
    Finset (Fin (n * t) → Fin 2) := (P i).image (extendVec t)
theorem binWeight_mem_extendedClass (hP : IsWeightTwoPartition n s c P) {i : Fin s}
    {w : Fin (n * t) → Fin 2} (hw : w ∈ extendedClass t P i) : binWeight w = 2 * t := by
  rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
  rw [binWeight_extendVec, mem_weightTwoVectors_iff.mp (hP.subset i hv), Nat.mul_comm]
theorem hammingDist_mem_extendedClass_eq (hP : IsWeightTwoPartition n s c P) {i : Fin s}
    {w₁ w₂ : Fin (n * t) → Fin 2} (h₁ : w₁ ∈ extendedClass t P i) (h₂ : w₂ ∈ extendedClass t P i)
    (hne : w₁ ≠ w₂) : hammingDist w₁ w₂ = 4 * t := by
  rcases Finset.mem_image.mp h₁ with ⟨u, hu, rfl⟩; rcases Finset.mem_image.mp h₂ with ⟨v, hv, rfl⟩
  rw [hammingDist_extendVec, hP.hammingDist_eq_four i u hu v hv (fun h ↦ hne (congrArg _ h)),
    Nat.mul_comm]
theorem card_extendedClass (hP : IsWeightTwoPartition n s c P) (ht : 1 ≤ t) (i : Fin s) :
    (extendedClass t P i).card = c := by
  rw [extendedClass, Finset.card_image_of_injective _ (extendVec_injective ht), hP.card_eq i]
theorem pairwise_disjoint_extendedClass (hP : IsWeightTwoPartition n s c P) (ht : 1 ≤ t) :
    Pairwise (fun i j : Fin s ↦ Disjoint (extendedClass t P i) (extendedClass t P j)) := by
  intro i j hij; rw [Finset.disjoint_left]; intro w hwi hwj
  rcases Finset.mem_image.mp hwi with ⟨u, hu, rfl⟩; rcases Finset.mem_image.mp hwj with ⟨v, hv, heq⟩
  exact Finset.disjoint_left.mp (hP.pairwise_disjoint hij) hu (extendVec_injective ht heq ▸ hv)
theorem biUnion_extendedClass_eq (hP : IsWeightTwoPartition n s c P) :
    Finset.univ.biUnion (extendedClass t P) = (weightTwoVectors n).image (extendVec t) := by
  rw [← hP.biUnion_eq, Finset.biUnion_image]; rfl
theorem card_biUnion_extendedClass (hP : IsWeightTwoPartition n s c P) (ht : 1 ≤ t) :
    (Finset.univ.biUnion (extendedClass t P)).card = s * c := by
  rw [Finset.card_biUnion (fun i _ j _ hij ↦ pairwise_disjoint_extendedClass hP ht hij)]
  simp [card_extendedClass hP ht]
theorem binWeight_mem_biUnion_extendedClass (hP : IsWeightTwoPartition n s c P)
    {w : Fin (n * t) → Fin 2} (hw : w ∈ Finset.univ.biUnion (extendedClass t P)) :
    binWeight w = 2 * t := by
  rcases Finset.mem_biUnion.mp hw with ⟨i, _, hwi⟩; exact binWeight_mem_extendedClass hP hwi
theorem two_mul_le_hammingDist_biUnion_extendedClass (hP : IsWeightTwoPartition n s c P)
    {w₁ w₂ : Fin (n * t) → Fin 2} (h₁ : w₁ ∈ Finset.univ.biUnion (extendedClass t P))
    (h₂ : w₂ ∈ Finset.univ.biUnion (extendedClass t P)) (hne : w₁ ≠ w₂) :
    2 * t ≤ hammingDist w₁ w₂ := by
  rw [biUnion_extendedClass_eq hP] at h₁ h₂
  rcases Finset.mem_image.mp h₁ with ⟨u, hu, rfl⟩; rcases Finset.mem_image.mp h₂ with ⟨v, hv, rfl⟩
  rw [hammingDist_extendVec, Nat.mul_comm t]
  exact Nat.mul_le_mul_right t
    (two_le_hammingDist_of_mem_weightTwoVectors hu hv (fun h ↦ hne (congrArg _ h)))
/-! ### 4. The Three Identifying Vector Classes $\mathcal{A}$, $\mathcal{B}$, and $\mathcal{C}$ -/
/-- Identifying vector of the first class $\mathcal{A}$: $(1^{3t} \| 0^{n t})$ (Section 3.1). -/
def idVecA (n t : ℕ) : Fin ((n + 3) * t) → Fin 2 := fun j ↦ if j.val < 3 * t then 1 else 0
/-- The first identifying vector class $\mathcal{A} = \{\mathrm{idVecA}(n, t)\}$. -/
def classA (n t : ℕ) : Finset (Fin ((n + 3) * t) → Fin 2) := {idVecA n t}
private def prefixVecA (n : ℕ) : Fin (n + 3) → Fin 2 := fun k ↦ if k.val < 3 then 1 else 0
private lemma idVecA_eq_extendVec (n t : ℕ) : idVecA n t = extendVec t (prefixVecA n) := by
  funext j; dsimp [idVecA, extendVec, prefixVecA, finDiv]
  have ht : 0 < t := Nat.pos_of_ne_zero
    (by rintro rfl; exact Nat.not_lt_zero j.val (by simpa using j.isLt))
  simp only [Nat.div_lt_iff_lt_mul ht]
@[simp] theorem binWeight_idVecA (n t : ℕ) : binWeight (idVecA n t) = 3 * t := by
  rw [idVecA_eq_extendVec, binWeight_extendVec, binWeight_def, show pivotFinset (prefixVecA n) =
    Finset.univ.filter (fun k : Fin (n + 3) ↦ k.val < 3) by ext k; simp [prefixVecA],
    card_filter_lt (by omega), Nat.mul_comm]
@[simp] theorem colHeight_ferrersDiagramOfVec_idVecA (n t : ℕ)
    (c : Fin ((n + 3) * t - binWeight (idVecA n t))) :
    (ferrersDiagramOfVec (idVecA n t)).colHeight c = 3 * t := by
  have hlt : c.val + 3 * t < (n + 3) * t := by have := c.isLt; have := binWeight_idVecA n t; omega
  refine (nonPivotOrderEmb_and_colHeight_eq c (3 * t) hlt (by simp [idVecA]) ?_).2
  rw [show (pivotFinset (idVecA n t)).filter (· < ⟨c.val + 3 * t, hlt⟩) =
      pivotFinset (idVecA n t) by
    ext j; simp only [Finset.mem_filter, mem_pivotFinset_iff, and_iff_left_iff_imp, idVecA,
      ite_eq_left_iff, zero_ne_one, imp_false, not_not, Fin.lt_def]; intro _; omega,
    ← binWeight_def, binWeight_idVecA]
theorem ferrersDiagramOfVec_idVecA_eq_full (n t : ℕ) :
    (ferrersDiagramOfVec (idVecA n t)).castDim (binWeight_idVecA n t)
      (by rw [binWeight_idVecA, Nat.add_mul]; omega) = RectFerrersDiagram.full (3 * t) (n * t) :=
  RectFerrersDiagram.ext (funext fun c ↦ by simp)
/-- Binary prefix pattern `(1, 0, 0) ‖ v` in `Fin (n + 3) → Fin 2`. -/
def prefixVecB (v : Fin n → Fin 2) (k : Fin (n + 3)) : Fin 2 :=
  if k.val = 0 then 1 else if h : k.val < 3 then 0 else v ⟨k.val - 3, by omega⟩
private lemma prefixVecB_of_ge_three (v : Fin n → Fin 2) {k : Fin (n + 3)} (hk3 : ¬ k.val < 3) :
    prefixVecB v k = v ⟨k.val - 3, by omega⟩ := by
  dsimp [prefixVecB]; have hk0 : k.val ≠ 0 := by omega
  simp [hk0, hk3]
/-- Identifying vector of the second class $\mathcal{B}$ associated to $v \in \mathbb{F}_2^n$:
$(1^t\ 0^t\ 0^t \| E_t(v)) = E_t((1, 0, 0) \| v) \in \mathbb{F}_2^{(n + 3) t}$ (Section 3.1). -/
def idVecB (n t : ℕ) (v : Fin n → Fin 2) : Fin ((n + 3) * t) → Fin 2 := extendVec t (prefixVecB v)
private lemma idVecB_of_lt_three_mul (v : Fin n → Fin 2) {j : Fin ((n + 3) * t)}
    (hj : j.val < 3 * t) : idVecB n t v j = if j.val < t then 1 else 0 := by
  have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have h3 : j.val / t < 3 := (Nat.div_lt_iff_lt_mul ht).mpr hj
  dsimp [idVecB, extendVec, prefixVecB, finDiv]; simp [h3, Nat.div_eq_zero_iff, ht.ne']
/-- The $i$-th second-class identifying vector set
$\mathcal{B}_i = \{(1^t 0^t 0^t \| w) \mid w \in Q_i\}$ (Section 3.1, line 410). -/
def classBi (t : ℕ) (P : Fin s → Finset (Fin n → Fin 2)) (i : Fin s) :
    Finset (Fin ((n + 3) * t) → Fin 2) := (P i).image (idVecB n t)
/-- The union $\mathcal{B} = \bigcup_{i=1}^s \mathcal{B}_i$ of all second-class identifying vectors
(Section 3.1, line 412). -/
def classB (t : ℕ) (P : Fin s → Finset (Fin n → Fin 2)) :
    Finset (Fin ((n + 3) * t) → Fin 2) := Finset.univ.biUnion (classBi t P)
private def shiftAdd3Emb (n : ℕ) : Fin n ↪ Fin (n + 3) :=
  ⟨fun i ↦ ⟨i.val + 3, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
@[simp] private lemma shiftAdd3Emb_val (n : ℕ) (i : Fin n) :
    (shiftAdd3Emb n i).val = i.val + 3 := rfl
@[simp] private lemma prefixVecB_shiftAdd3Emb (v : Fin n → Fin 2) (i : Fin n) :
    prefixVecB v (shiftAdd3Emb n i) = v i :=
  prefixVecB_of_ge_three v (by change ¬ i.val + 3 < 3; omega)
private lemma filter_fin_add_three (p : Fin (n + 3) → Prop) [DecidablePred p]
    (S : Finset (Fin (n + 3))) (hS : ∀ k : Fin (n + 3), k.val < 3 → (p k ↔ k ∈ S))
    (hS3 : ∀ k ∈ S, k.val < 3) : Finset.univ.filter p =
      S ∪ (Finset.univ.filter (fun i : Fin n ↦ p (shiftAdd3Emb n i))).map (shiftAdd3Emb n) := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_map, Fin.ext_iff, shiftAdd3Emb_val]
  by_cases hk3 : k.val < 3
  · rw [hS k hk3]; exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨a, _, ha⟩ ↦ by omega⟩
  · refine ⟨fun hp ↦ Or.inr ⟨⟨k.val - 3, by omega⟩, by convert hp; ext; dsimp; omega,
      by dsimp; omega⟩, fun h ↦ h.elim (fun hkS ↦ (hk3 (hS3 k hkS)).elim)
        fun ⟨a, ha, hak⟩ ↦ by convert ha; ext; dsimp; omega⟩
private lemma card_filter_fin_add_three (p : Fin (n + 3) → Prop) [DecidablePred p]
    (S : Finset (Fin (n + 3))) (hS : ∀ k : Fin (n + 3), k.val < 3 → (p k ↔ k ∈ S))
    (hS3 : ∀ k ∈ S, k.val < 3) : (Finset.univ.filter p).card =
      S.card + (Finset.univ.filter (fun i : Fin n ↦ p (shiftAdd3Emb n i))).card := by
  rw [filter_fin_add_three p S hS hS3, Finset.card_union_of_disjoint, Finset.card_map]
  rw [Finset.disjoint_left]; rintro k hkS hkM; rcases Finset.mem_map.mp hkM with ⟨a, _, rfl⟩
  have := hS3 _ hkS; dsimp at this; omega
private lemma pivotFinset_prefixVecB (v : Fin n → Fin 2) :
    pivotFinset (prefixVecB v) = insert ⟨0, by omega⟩ ((pivotFinset v).map (shiftAdd3Emb n)) := by
  simpa [pivotFinset_def] using filter_fin_add_three (fun k ↦ prefixVecB v k = 1) {⟨0, by omega⟩}
    (fun k hk ↦ by rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ k.val = 2) with h | h | h <;>
      simp [prefixVecB, Fin.ext_iff, h])
    (fun k hk ↦ by simp only [Finset.mem_singleton, Fin.ext_iff] at hk; omega)
private lemma binWeight_prefixVecB (v : Fin n → Fin 2) :
    binWeight (prefixVecB v) = 1 + binWeight v := by
  rw [binWeight_def, pivotFinset_prefixVecB, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
    Finset.card_map, ← binWeight_def, Nat.add_comm]
private lemma hammingDist_prefixVecA_prefixVecB (v : Fin n → Fin 2) :
    hammingDist (prefixVecA n) (prefixVecB v) = 2 + binWeight v := by
  have h01 (x : Fin 2) : (0 ≠ x) ↔ x = 1 := by fin_cases x <;> decide
  change (Finset.univ.filter (fun k : Fin (n + 3) ↦ prefixVecA n k ≠ prefixVecB v k)).card = _
  rw [card_filter_fin_add_three _ {⟨1, by omega⟩, ⟨2, by omega⟩}
    (fun k hk ↦ by rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ k.val = 2) with h | h | h <;>
      simp [prefixVecA, prefixVecB, Fin.ext_iff, h])
    (fun k hk ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hk; omega),
    Finset.card_pair (by simp [Fin.ext_iff])]
  congr 1; congr 1; ext i; simp [prefixVecA, h01, mem_pivotFinset_iff]
private lemma hammingDist_prefixVecB (u v : Fin n → Fin 2) :
    hammingDist (prefixVecB u) (prefixVecB v) = hammingDist u v := by
  change (Finset.univ.filter (fun k : Fin (n + 3) ↦ prefixVecB u k ≠ prefixVecB v k)).card = _
  simpa [hammingDist] using card_filter_fin_add_three (fun k ↦ prefixVecB u k ≠ prefixVecB v k) ∅
    (fun k _ ↦ by dsimp [prefixVecB]; split_ifs <;> simp) (by simp)
theorem binWeight_idVecB {v : Fin n → Fin 2} (hv : v ∈ weightTwoVectors n) :
    binWeight (idVecB n t v) = 3 * t := by
  rw [idVecB, binWeight_extendVec, binWeight_prefixVecB, mem_weightTwoVectors_iff.mp hv,
    Nat.mul_comm]
theorem hammingDist_idVecA_idVecB {v : Fin n → Fin 2} (hv : v ∈ weightTwoVectors n) :
    hammingDist (idVecA n t) (idVecB n t v) = 4 * t := by
  rw [idVecA_eq_extendVec, idVecB, hammingDist_extendVec, hammingDist_prefixVecA_prefixVecB,
    mem_weightTwoVectors_iff.mp hv, Nat.mul_comm]
@[simp] theorem hammingDist_idVecB (n t : ℕ) (u v : Fin n → Fin 2) :
    hammingDist (idVecB n t u) (idVecB n t v) = t * hammingDist u v := by
  rw [idVecB, idVecB, hammingDist_extendVec, hammingDist_prefixVecB]
theorem idVecB_injective {t : ℕ} (ht : 0 < t) : Function.Injective (idVecB n t) := by
  intro u v huv; have hd : hammingDist (idVecB n t u) (idVecB n t v) = 0 := by
    rw [huv, hammingDist_self]
  rw [hammingDist_idVecB, mul_eq_zero, or_iff_right ht.ne'] at hd; exact hammingDist_eq_zero.mp hd
theorem hammingDist_mem_classBi_eq {P : Fin s → Finset (Fin n → Fin 2)}
    (hP : IsWeightTwoPartition n s c P) {i : Fin s} {w₁ w₂ : Fin ((n + 3) * t) → Fin 2}
    (h₁ : w₁ ∈ classBi t P i) (h₂ : w₂ ∈ classBi t P i) (hne : w₁ ≠ w₂) :
    hammingDist w₁ w₂ = 4 * t := by
  rcases Finset.mem_image.mp h₁ with ⟨u, hu, rfl⟩; rcases Finset.mem_image.mp h₂ with ⟨v, hv, rfl⟩
  rw [hammingDist_idVecB, hP.hammingDist_eq_four i u hu v hv (fun h ↦ hne (congrArg _ h)),
    Nat.mul_comm]
theorem two_mul_le_hammingDist_classB {P : Fin s → Finset (Fin n → Fin 2)}
    (hP : IsWeightTwoPartition n s c P) {w₁ w₂ : Fin ((n + 3) * t) → Fin 2}
    (h₁ : w₁ ∈ classB t P) (h₂ : w₂ ∈ classB t P) (hne : w₁ ≠ w₂) : 2 * t ≤ hammingDist w₁ w₂ := by
  rcases Finset.mem_biUnion.mp h₁ with ⟨i, _, hi⟩; rcases Finset.mem_biUnion.mp h₂ with ⟨j, _, hj⟩
  rcases Finset.mem_image.mp hi with ⟨u, hu, rfl⟩; rcases Finset.mem_image.mp hj with ⟨v, hv, rfl⟩
  rw [hammingDist_idVecB, Nat.mul_comm t]
  exact Nat.mul_le_mul_right t (two_le_hammingDist_of_mem_weightTwoVectors
    (hP.subset i hu) (hP.subset j hv) (fun h ↦ hne (congrArg _ h)))
lemma pivotOrderEmb_idVecB_of_lt (v : Fin n → Fin 2) (i : Fin (binWeight (idVecB n t v)))
    (hi : i.val < t) : pivotOrderEmb (idVecB n t v) i =
      ⟨i.val, by have := Nat.mul_le_mul_right t (by omega : 3 ≤ n + 3); omega⟩ := by
  refine pivotOrderEmb_eq_of_card_filter_lt i _
    (by rw [idVecB_of_lt_three_mul v (by dsimp; omega)]; simp [hi]) ?_
  rw [show (pivotFinset (idVecB n t v)).filter (· < _) =
    Finset.univ.filter (fun j : Fin ((n + 3) * t) ↦ j.val < i.val) by
    ext j; simp only [Finset.mem_filter, mem_pivotFinset_iff, Finset.mem_univ, true_and,
      Fin.lt_def, and_iff_right_iff_imp]; intro hj
    rw [idVecB_of_lt_three_mul v (by omega)]; simp [lt_trans hj hi]]
  exact card_filter_lt (by have := Nat.mul_le_mul_right t (by omega : 3 ≤ n + 3); omega)
lemma nonPivotOrderEmb_and_colHeight_idVecB_of_lt (v : Fin n → Fin 2)
    (c : Fin ((n + 3) * t - binWeight (idVecB n t v))) (hc : c.val < 2 * t) :
    nonPivotOrderEmb (idVecB n t v) c =
      ⟨c.val + t, by have := Nat.mul_le_mul_right t (by omega : 3 ≤ n + 3); omega⟩ ∧
    (ferrersDiagramOfVec (idVecB n t v)).colHeight c = t := by
  have hlt : c.val + t < (n + 3) * t := by
    have := Nat.mul_le_mul_right t (by omega : 3 ≤ n + 3); omega
  refine nonPivotOrderEmb_and_colHeight_eq c t hlt (by
    rw [idVecB_of_lt_three_mul v (by dsimp; omega)]; dsimp; split_ifs <;> first | rfl | omega) ?_
  rw [show (pivotFinset (idVecB n t v)).filter (· < ⟨c.val + t, hlt⟩) =
    Finset.univ.filter (fun j : Fin ((n + 3) * t) ↦ j.val < t) by
    ext j; simp only [Finset.mem_filter, mem_pivotFinset_iff, Finset.mem_univ, true_and, Fin.lt_def]
    by_cases hj3 : j.val < 3 * t
    · rw [idVecB_of_lt_three_mul v hj3]; split_ifs <;> simp <;> omega
    · exact ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ by omega⟩]
  exact card_filter_lt (by have := Nat.mul_le_mul_right t (by omega : 3 ≤ n + 3); omega)
/-- Every Ferrers diagram corresponding to $w \in \mathcal{B}$ has a common $t \times 2t$ full
quasi-pending block in its leftmost $2t$ columns (Section 3.1, line 454). -/
theorem hasQuasiPendingBlock_ferrersDiagramOfVec_idVecB (hn : 3 ≤ n) (ht : 1 ≤ t)
    {v : Fin n → Fin 2} (hv : v ∈ weightTwoVectors n) :
    (ferrersDiagramOfVec (idVecB n t v)).HasQuasiPendingBlock t (2 * t) := by
  have hwt := binWeight_idVecB (t := t) hv; have hadd := Nat.add_mul n 3 t
  have hnt : 3 * t ≤ n * t := Nat.mul_le_mul_right t hn
  refine RectFerrersDiagram.hasQuasiPendingBlock_of_colHeight_le (by omega) (by omega)
    (fun c hc ↦ (nonPivotOrderEmb_and_colHeight_idVecB_of_lt v c hc).2.le) ⟨⟨0, by omega⟩,
      by dsimp; omega,
      (nonPivotOrderEmb_and_colHeight_idVecB_of_lt v ⟨0, by omega⟩ (by dsimp; omega)).2.ge⟩
/-- The residual $(3t) \times (n t - 2t)$ Ferrers diagram $\mathcal{F}_w$ of
$w = \mathrm{idVecB}(n, t, v)$ obtained by deleting its leftmost $2t$ quasi-pending columns. -/
def residualDiagramOfVecB (n t : ℕ) (v : Fin n → Fin 2) :
    RectFerrersDiagram (3 * t) (n * t - 2 * t) :=
  (ferrersDiagramOfVec (idVecB n t v)).clampShift (3 * t) (n * t - 2 * t) (2 * t)
/-- Explicit residual $(3t) \times (n t - 2t)$ Ferrers diagram
$\mathcal{F}_{i,j} = [t^{(i-1)t}, (2t)^{(j-i-1)t}, (3t)^{(n-j)t}]$ for $u_{i,j} \in \mathcal{B}$
(Section 3.2.1, line 499; 0-indexed $i < j \in \text{Fin } n$). -/
def residualDiagramB (n t : ℕ) (i j : Fin n) : RectFerrersDiagram (3 * t) (n * t - 2 * t) where
  colHeight c :=
    if c.val < i.val * t then t else if c.val < (j.val - 1) * t then 2 * t else 3 * t
  colHeight_le _ := by split_ifs <;> omega
  colHeight_mono _ _ hab := by have h : _ ≤ _ := Fin.le_def.mp hab; dsimp only; split_ifs <;> omega
private lemma colHeight_prefixVecB_pairVec {i j : Fin n} (hij : i < j)
    (c₀ : Fin (n + 3 - binWeight (prefixVecB (pairVec i j)))) (hc₀ : 2 ≤ c₀.val) :
    (ferrersDiagramOfVec (prefixVecB (pairVec i j))).colHeight c₀ =
      if c₀.val - 2 < i.val then 1 else if c₀.val - 2 < j.val - 1 then 2 else 3 := by
  have hij_lt : i.val < j.val := hij
  let p0 : Fin (n + 3) := ⟨0, by omega⟩
  let pi : Fin (n + 3) := ⟨i.val + 3, by omega⟩; let pj : Fin (n + 3) := ⟨j.val + 3, by omega⟩
  have hpiv_set : pivotFinset (prefixVecB (pairVec i j)) = {p0, pi, pj} := by
    have hp : pivotFinset (pairVec i j) = {i, j} := by
      ext a; simp only [mem_pivotFinset_iff, pairVec_apply, Finset.mem_insert, Finset.mem_singleton]
      split_ifs with h <;> [simpa using h; simp [h]]
    rw [pivotFinset_prefixVecB, hp, Finset.map_insert, Finset.map_singleton]; rfl
  have hwt : binWeight (prefixVecB (pairVec i j)) = 3 := by
    rw [binWeight_prefixVecB, mem_weightTwoVectors_iff.mp (pairVec_mem_weightTwoVectors hij.ne)]
  set h := if c₀.val - 2 < i.val then 1 else if c₀.val - 2 < j.val - 1 then 2 else 3
  have hlt : c₀.val + h < n + 3 := by have := c₀.isLt; dsimp [h]; split_ifs <;> omega
  have hv0 : prefixVecB (pairVec i j) ⟨c₀.val + h, hlt⟩ = 0 := by
    rw [prefixVecB_of_ge_three _ (by dsimp [h]; split_ifs <;> omega)]
    rw [pairVec_apply]; have : c₀.val + h - 3 ≠ i.val ∧ c₀.val + h - 3 ≠ j.val := by
      dsimp [h]; split_ifs <;> omega
    simp [Fin.ext_iff, this.1, this.2]
  refine (nonPivotOrderEmb_and_colHeight_eq c₀ h hlt hv0 ?_).2
  have hfilt (S : Finset (Fin (n + 3)))
      (hS : ∀ k : Fin (n + 3), (k = p0 ∨ k = pi ∨ k = pj) ∧ k.val < c₀.val + h ↔ k ∈ S) :
      ((pivotFinset (prefixVecB (pairVec i j))).filter (· < ⟨c₀.val + h, hlt⟩)).card = S.card :=
    congrArg Finset.card (by rw [hpiv_set]; ext k; simpa [Fin.lt_def] using hS k)
  dsimp [h] at hfilt ⊢; split_ifs at hfilt ⊢ with h1 h2
  · rw [hfilt {p0} (fun k ↦ by
      simp only [Finset.mem_singleton, p0, pi, pj, Fin.ext_iff]; omega), Finset.card_singleton]
  · rw [hfilt {p0, pi} (fun k ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, p0, pi, pj, Fin.ext_iff]; omega),
      Finset.card_pair (by simp [p0, pi, Fin.ext_iff])]
  · rw [hfilt (pivotFinset (prefixVecB (pairVec i j))) (fun k ↦ by
      rw [hpiv_set]; simp only [Finset.mem_insert, Finset.mem_singleton, p0, pi, pj, Fin.ext_iff]
      omega), ← binWeight_def, hwt]
theorem colHeight_ferrersDiagramOfVec_idVecB_pairVec {i j : Fin n} (hij : i < j)
    (c : Fin (n * t - 2 * t)) :
    (ferrersDiagramOfVec (idVecB n t (pairVec i j))).colHeight
      ⟨2 * t + c.val, by
        have := binWeight_idVecB (t := t) (pairVec_mem_weightTwoVectors hij.ne)
        have := Nat.add_mul n 3 t; omega⟩ = (residualDiagramB n t i j).colHeight c := by
  have ht : 0 < t := Nat.pos_of_ne_zero
    (by rintro rfl; exact Nat.not_lt_zero c.val (by simpa using c.isLt))
  have hwt_ex : binWeight (extendVec t (prefixVecB (pairVec i j))) = 3 * t := by
    rw [← idVecB, binWeight_idVecB (t := t) (pairVec_mem_weightTwoVectors hij.ne)]
  set k : Fin ((n + 3) * t - binWeight (extendVec t (prefixVecB (pairVec i j)))) :=
    ⟨2 * t + c.val, by have := Nat.add_mul n 3 t; omega⟩
  change (ferrersDiagramOfVec (extendVec t (prefixVecB (pairVec i j)))).colHeight k =
    (residualDiagramB n t i j).colHeight c
  rw [(nonPivotOrderEmb_and_colHeight_extendVec t (prefixVecB (pairVec i j)) k).2]
  have hdiv : (2 * t + c.val) / t = 2 + c.val / t := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.add_comm]
  rw [colHeight_prefixVecB_pairVec hij ⟨k.val / t, (Nat.div_lt_iff_lt_mul ht).mpr (by
      rw [Nat.sub_mul, Nat.mul_comm (binWeight (prefixVecB (pairVec i j))), ← binWeight_extendVec]
      exact k.isLt)⟩ (by change 2 ≤ (2 * t + c.val) / t; rw [hdiv]; exact Nat.le_add_right 2 _)]
  dsimp [residualDiagramB, k]
  simp only [hdiv, Nat.add_sub_cancel_left, Nat.div_lt_iff_lt_mul ht]; split_ifs <;> ring
@[simp] theorem residualDiagramOfVecB_pairVec {i j : Fin n} (hij : i < j) :
    residualDiagramOfVecB n t (pairVec i j) = residualDiagramB n t i j := by
  have hwt := binWeight_idVecB (t := t) (pairVec_mem_weightTwoVectors hij.ne)
  have hadd := Nat.add_mul n 3 t
  refine RectFerrersDiagram.ext (funext fun c ↦ ?_)
  dsimp [residualDiagramOfVecB, RectFerrersDiagram.clampShift]
  have hlt : 2 * t + c.val < (n + 3) * t - binWeight (idVecB n t (pairVec i j)) := by omega
  simp only [hlt, ↓reduceDIte, colHeight_ferrersDiagramOfVec_idVecB_pairVec hij c]
  exact min_eq_right ((residualDiagramB n t i j).colHeight_le c)
/-- The half-block vector $\alpha = (1^{t/2}\ 0^{t/2}) \in \mathbb{F}_2^t$ (Section 3.1). -/
def alphaVec (t : ℕ) : Fin t → Fin 2 := fun j ↦ if j.val < t / 2 then 1 else 0
/-- The half-block vector $\beta = (0^{t/2}\ 1^{t/2}) \in \mathbb{F}_2^t$ (Section 3.1). -/
def betaVec (t : ℕ) : Fin t → Fin 2 := fun j ↦ if j.val < t / 2 then 0 else 1
@[simp] theorem hammingDist_alphaVec_betaVec (t : ℕ) :
    hammingDist (alphaVec t) (betaVec t) = t := by
  change (Finset.univ.filter (fun j : Fin t ↦ alphaVec t j ≠ betaVec t j)).card = t
  rw [Finset.filter_true_of_mem fun j _ ↦ by dsimp [alphaVec, betaVec]; split_ifs <;> decide,
    Finset.card_univ, Fintype.card_fin]
/-- The 8 half-block bit patterns in $\{0, 1\}^8$ generating $u_1, \dots, u_8$ from
$\alpha = (1^a, 0^a)$ and $\beta = (0^a, 1^a)$ (Section 3.1, lines 417–434). -/
def patternU : Fin 8 → Fin 8 → Fin 2
  | 0 => ![1, 0, 1, 0, 1, 0, 1, 0] | 1 => ![0, 1, 0, 1, 1, 0, 1, 0]
  | 2 => ![0, 1, 1, 0, 0, 1, 1, 0] | 3 => ![0, 1, 1, 0, 1, 0, 0, 1]
  | 4 => ![1, 0, 0, 1, 1, 0, 0, 1] | 5 => ![1, 0, 1, 0, 0, 1, 0, 1]
  | 6 => ![1, 0, 0, 1, 0, 1, 1, 0] | 7 => ![0, 1, 0, 1, 0, 1, 0, 1]
/-- The 14 half-block bit patterns in $\{0, 1\}^{14}$ prepending $(0^a, 0^a, 1^a, 1^a, 0^a, 0^a)$
to `patternU m`. -/
def patternC (m : Fin 8) : Fin 14 → Fin 2 :=
  fun k ↦ if hk : k.val < 6 then (![0, 0, 1, 1, 0, 0] : Fin 6 → Fin 2) ⟨k.val, hk⟩
    else patternU m ⟨k.val - 6, by omega⟩
/-- The vector $u_m \in \mathbb{F}_2^{n t}$ ($0 \le m < 8$, corresponding to $u_1, \dots, u_8$ in
Section 3.1, lines 417–434). -/
def vecU (n t : ℕ) (m : Fin 8) : Fin (n * t) → Fin 2 :=
  fun j ↦ if h : 0 < t / 2 ∧ j.val / (t / 2) < 8 then patternU m ⟨j.val / (t / 2), h.2⟩ else 0
/-- The identifying vector $v_m = (0^t\ 1^t\ 0^t \| u_m) \in \mathbb{F}_2^{(n + 3) t}$
($0 \le m < 8$, corresponding to $v_1, \dots, v_8$ in Section 3.1, lines 438–443). -/
def idVecC (n t : ℕ) (m : Fin 8) : Fin ((n + 3) * t) → Fin 2 :=
  fun j ↦ if h : 0 < t / 2 ∧ j.val / (t / 2) < 14 then patternC m ⟨j.val / (t / 2), h.2⟩ else 0
/-- The active index subset of `Fin 8` for class $\mathcal{C}$: all 8 indices when $q^t \ge 8$, and
the first 4 indices $\{0, 1, 2, 3\}$ when $q^t < 8$ (e.g. $q^t = 4$; Section 3.1, line 438). -/
def classCIndices (q t : ℕ) : Finset (Fin 8) :=
  if 8 ≤ q ^ t then Finset.univ else Finset.univ.filter (fun m : Fin 8 ↦ m.val < 4)
/-- The third identifying vector class $\mathcal{C} \subseteq \mathbb{F}_2^{(n + 3) t}$
(Section 3.1, line 438). -/
def classC (n t q : ℕ) : Finset (Fin ((n + 3) * t) → Fin 2) :=
  (classCIndices q t).image (idVecC n t)
private def baseVecC (n : ℕ) (m : Fin 8) : Fin (2 * (n + 3)) → Fin 2 :=
  fun k ↦ if hk : k.val < 14 then patternC m ⟨k.val, hk⟩ else 0
private lemma mul_eq_two_mul_div_two (n : ℕ) {t : ℕ} (ht : Even t) :
    (n + 3) * t = (2 * (n + 3)) * (t / 2) := by
  obtain ⟨a, rfl⟩ := ht; rw [show (a + a) / 2 = a by omega]; ring
private lemma idVecC_eq_extendVec_comp_cast {n t : ℕ} (ht : Even t) (ht2 : 2 ≤ t) (m : Fin 8) :
    idVecC n t m = extendVec (t / 2) (baseVecC n m) ∘ Fin.cast (mul_eq_two_mul_div_two n ht) := by
  have ha : 0 < t / 2 := by omega
  funext j; dsimp [idVecC, extendVec, baseVecC, finDiv]
  by_cases hlt : j.val / (t / 2) < 14 <;> simp [ha, hlt]
private def embed14 (hn : 4 ≤ n) : Fin 14 ↪ Fin (2 * (n + 3)) :=
  ⟨fun k ↦ ⟨k.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
@[simp] private lemma embed14_val (hn : 4 ≤ n) (a : Fin 14) : (embed14 hn a).val = a.val := rfl
@[simp] private lemma baseVecC_embed14 (hn : 4 ≤ n) (m : Fin 8) (a : Fin 14) :
    baseVecC n m (embed14 hn a) = patternC m a := by
  change (if hk : a.val < 14 then patternC m ⟨a.val, hk⟩ else 0) = patternC m a; simp
private lemma filter_map_embed14 (hn : 4 ≤ n) (p : Fin (2 * (n + 3)) → Prop) [DecidablePred p]
    (h14 : ∀ k : Fin (2 * (n + 3)), ¬ k.val < 14 → ¬ p k) : Finset.univ.filter p =
      (Finset.univ.filter (fun a : Fin 14 ↦ p (embed14 hn a))).map (embed14 hn) := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  by_cases hk : k.val < 14
  · exact ⟨fun h ↦ ⟨⟨k.val, hk⟩, h, rfl⟩, fun ⟨a, ha, hak⟩ ↦ hak ▸ ha⟩
  · exact ⟨fun h ↦ (h14 k hk h).elim, fun ⟨a, _, hak⟩ ↦ (hk (hak ▸ a.isLt)).elim⟩
private lemma binWeight_baseVecC (hn : 4 ≤ n) (m : Fin 8) : binWeight (baseVecC n m) = 6 := by
  change (Finset.univ.filter (fun k ↦ baseVecC n m k = 1)).card = 6
  rw [filter_map_embed14 hn _ (fun k hk ↦ by simp [baseVecC, hk]), Finset.card_map]
  simp only [baseVecC_embed14]; exact (by fin_cases m <;> decide : binWeight (patternC m) = 6)
theorem binWeight_idVecC (hn : 4 ≤ n) (ht : Even t) (ht2 : 2 ≤ t) (m : Fin 8) :
    binWeight (idVecC n t m) = 3 * t := by
  rw [idVecC_eq_extendVec_comp_cast ht ht2 m, binWeight_comp_cast, binWeight_extendVec,
    binWeight_baseVecC hn m]; obtain ⟨a, rfl⟩ := ht; omega
private def baseVecA (n : ℕ) : Fin (2 * (n + 3)) → Fin 2 := fun k ↦ if k.val < 6 then 1 else 0
theorem hammingDist_idVecA_idVecC (hn : 4 ≤ n) (ht : Even t) (ht2 : 2 ≤ t) (m : Fin 8) :
    hammingDist (idVecA n t) (idVecC n t m) = 4 * t := by
  have hA : idVecA n t =
      extendVec (t / 2) (baseVecA n) ∘ Fin.cast (mul_eq_two_mul_div_two n ht) := by
    funext j; dsimp [idVecA, extendVec, baseVecA, finDiv]; have ha : 0 < t / 2 := by omega
    simp only [Nat.div_lt_iff_lt_mul ha, show 6 * (t / 2) = 3 * t by obtain ⟨a, rfl⟩ := ht; omega]
  rw [hA, idVecC_eq_extendVec_comp_cast ht ht2 m, hammingDist_comp_cast, hammingDist_extendVec]
  have hbase : hammingDist (baseVecA n) (baseVecC n m) = 8 := by
    change (Finset.univ.filter (fun k ↦ baseVecA n k ≠ baseVecC n m k)).card = 8
    rw [filter_map_embed14 hn _ (fun k hk ↦ by
      have hk6 : ¬ k.val < 6 := by omega
      simp [baseVecA, baseVecC, hk, hk6]), Finset.card_map]
    have hpat : ∀ m' : Fin 8, (Finset.univ.filter (fun a : Fin 14 ↦
        (if a.val < 6 then (1 : Fin 2) else 0) ≠ patternC m' a)).card = 8 := by
      decide
    simp only [baseVecA, embed14_val, baseVecC_embed14]
    exact (congrArg Finset.card (Finset.filter_congr fun _ _ ↦ by rfl)).trans (hpat m)
  rw [hbase]; obtain ⟨a, rfl⟩ := ht; omega
private lemma prefixC6_apply (k : Fin 6) : (![0, 0, 1, 1, 0, 0] : Fin 6 → Fin 2) k =
    if k.val < 2 then 0 else if k.val < 4 then 1 else 0 := by fin_cases k <;> decide
private def patternB14 (b0 b1 b2 b3 : Fin 2) : Fin 14 → Fin 2 :=
  ![1, 1, 0, 0, 0, 0, b0, b0, b1, b1, b2, b2, b3, b3]
private lemma hammingDist_patternB14_patternC_ge (b0 b1 b2 b3 : Fin 2) (m : Fin 8) :
    8 ≤ hammingDist (patternB14 b0 b1 b2 b3) (patternC m) := by
  revert b0 b1 b2 b3 m; decide
theorem hammingDist_idVecB_idVecC_ge (hn : 4 ≤ n) (ht : Even t) (ht2 : 2 ≤ t) (v : Fin n → Fin 2)
    (m : Fin 8) : 4 * t ≤ hammingDist (idVecB n t v) (idVecC n t m) := by
  let baseB : Fin (2 * (n + 3)) → Fin 2 := fun k ↦
    prefixVecB v ⟨k.val / 2, by have := k.isLt; omega⟩
  have hB : idVecB n t v = extendVec (t / 2) baseB ∘ Fin.cast (mul_eq_two_mul_div_two n ht) := by
    funext j; dsimp [idVecB, extendVec, baseB, finDiv]; congr 1; ext
    dsimp only; rw [Nat.div_div_eq_div_mul, show t / 2 * 2 = t by obtain ⟨a, rfl⟩ := ht; omega]
  rw [hB, idVecC_eq_extendVec_comp_cast ht ht2 m, hammingDist_comp_cast, hammingDist_extendVec]
  let pB := patternB14 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) (v ⟨3, by omega⟩)
  have hpB (a : Fin 14) : baseB (embed14 hn a) = pB a := by
    fin_cases a <;> simp [baseB, pB, patternB14, prefixVecB]
  have hsub : (Finset.univ.filter (fun a : Fin 14 ↦ pB a ≠ patternC m a)).map (embed14 hn) ⊆
      Finset.univ.filter (fun k : Fin (2 * (n + 3)) ↦ baseB k ≠ baseVecC n m k) := by
    intro k hk; rcases Finset.mem_map.mp hk with ⟨a, ha, rfl⟩
    simpa [hpB, baseVecC_embed14] using (Finset.mem_filter.mp ha).2
  have h8 : 8 ≤ hammingDist baseB (baseVecC n m) := (hammingDist_patternB14_patternC_ge _ _ _ _
    m).trans (by simpa [hammingDist] using Finset.card_le_card hsub)
  rw [show 4 * t = (t / 2) * 8 by obtain ⟨a, rfl⟩ := ht; omega]; exact Nat.mul_le_mul_left _ h8
theorem hammingDist_idVecC_ge (hn : 4 ≤ n) (ht : Even t) (ht2 : 2 ≤ t) {m₁ m₂ : Fin 8}
    (hne : m₁ ≠ m₂) : 2 * t ≤ hammingDist (idVecC n t m₁) (idVecC n t m₂) := by
  rw [idVecC_eq_extendVec_comp_cast ht ht2 m₁, idVecC_eq_extendVec_comp_cast ht ht2 m₂,
    hammingDist_comp_cast, hammingDist_extendVec]
  have hbase : hammingDist (baseVecC n m₁) (baseVecC n m₂) =
      hammingDist (patternC m₁) (patternC m₂) := by
    change (Finset.univ.filter (fun k ↦ baseVecC n m₁ k ≠ baseVecC n m₂ k)).card = _
    rw [filter_map_embed14 hn _ (fun k hk ↦ by simp [baseVecC, hk]), Finset.card_map]; rfl
  rw [hbase, show 2 * t = (t / 2) * 4 by obtain ⟨a, rfl⟩ := ht; omega]
  exact Nat.mul_le_mul_left (t / 2)
    (by fin_cases m₁ <;> fin_cases m₂ <;> revert hne <;> decide)
theorem idVecC_injective (hn : 4 ≤ n) (ht : Even t) (ht2 : 2 ≤ t) :
    Function.Injective (idVecC n t) := by
  intro m₁ m₂ h; by_contra hne; have hd := hammingDist_idVecC_ge hn ht ht2 hne
  rw [h, hammingDist_self] at hd; omega
lemma idVecC_apply_of_lt_three_mul (ht : Even t) (ht2 : 2 ≤ t) (m : Fin 8)
    (j : Fin ((n + 3) * t)) (hj : j.val < 3 * t) :
    idVecC n t m j = if j.val < t then 0 else if j.val < 2 * t then 1 else 0 := by
  have ha : 0 < t / 2 := by omega
  have hdiv6 : j.val / (t / 2) < 6 :=
    (Nat.div_lt_iff_lt_mul ha).mpr (by obtain ⟨a, rfl⟩ := ht; omega)
  have hdiv14 : j.val / (t / 2) < 14 := by omega
  dsimp [idVecC, patternC]; simp only [ha, hdiv14, and_self, ↓reduceDIte, hdiv6, prefixC6_apply]
  have h1 : j.val < t ↔ j.val / (t / 2) < 2 := by
    rw [Nat.div_lt_iff_lt_mul ha]; obtain ⟨a, rfl⟩ := ht; omega
  have h2 : j.val < 2 * t ↔ j.val / (t / 2) < 4 := by
    rw [Nat.div_lt_iff_lt_mul ha]; obtain ⟨a, rfl⟩ := ht; omega
  simp only [h1, h2]
private def shiftAddTEmb (n t : ℕ) : Fin t ↪ Fin ((n + 3) * t) :=
  ⟨fun r ↦ ⟨r.val + t, by have := Nat.mul_le_mul_right t (by omega : 3 ≤ n + 3); omega⟩,
   fun _ _ h ↦ Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))⟩
@[simp] private lemma shiftAddTEmb_val (n t : ℕ) (r : Fin t) :
    (shiftAddTEmb n t r).val = r.val + t := rfl
private lemma card_filter_pivotFinset_idVecC_lt (ht : Even t) (ht2 : 2 ≤ t) (m : Fin 8)
    {x : ℕ} (hx : x ≤ 3 * t) (hlt : x < (n + 3) * t) :
    ((pivotFinset (idVecC n t m)).filter (· < ⟨x, hlt⟩)).card = min (x - t) t := by
  rw [show (pivotFinset (idVecC n t m)).filter (· < ⟨x, hlt⟩) =
      (Finset.univ.filter (fun r : Fin t ↦ r.val < min (x - t) t)).map (shiftAddTEmb n t) by
    ext j; simp only [Finset.mem_filter, mem_pivotFinset_iff, Finset.mem_map, Finset.mem_univ,
      true_and, Fin.lt_def, Fin.ext_iff, shiftAddTEmb_val]
    refine ⟨fun ⟨hj1, hjx⟩ ↦ ?_, fun ⟨r, hr, hjr⟩ ↦ ?_⟩
    · rw [idVecC_apply_of_lt_three_mul ht ht2 m j (by omega)] at hj1
      by_cases h1 : j.val < t <;> [simp [h1] at hj1; by_cases h2 : j.val < 2 * t]
      · exact ⟨⟨j.val - t, by omega⟩, by dsimp; omega, by dsimp; omega⟩
      · simp [h1, h2] at hj1
    · rw [idVecC_apply_of_lt_three_mul ht ht2 m j (by omega)]
      exact ⟨by split_ifs <;> first | rfl | omega, by omega⟩,
    Finset.card_map, card_filter_lt (min_le_right _ _)]
lemma pivotOrderEmb_idVecC_of_lt (ht : Even t) (ht2 : 2 ≤ t) (m : Fin 8)
    (i : Fin (binWeight (idVecC n t m))) (hi : i.val < t) :
    pivotOrderEmb (idVecC n t m) i =
      ⟨i.val + t, by have := Nat.mul_le_mul_right t (by omega : 3 ≤ n + 3); omega⟩ := by
  have hlt : i.val + t < (n + 3) * t := by
    have := Nat.mul_le_mul_right t (by omega : 3 ≤ n + 3); omega
  refine pivotOrderEmb_eq_of_card_filter_lt i ⟨i.val + t, hlt⟩ ?_ ?_
  · rw [idVecC_apply_of_lt_three_mul ht ht2 m _ (by dsimp; omega)]
    dsimp; split_ifs <;> first | rfl | omega
  · rw [card_filter_pivotFinset_idVecC_lt ht ht2 m (by omega) hlt]; omega
lemma nonPivotOrderEmb_and_colHeight_idVecC_of_lt (ht : Even t) (ht2 : 2 ≤ t) (m : Fin 8)
    (c : Fin ((n + 3) * t - binWeight (idVecC n t m))) (hc : c.val < 2 * t) :
    (nonPivotOrderEmb (idVecC n t m) c).val = (if c.val < t then c.val else c.val + t) ∧
    (ferrersDiagramOfVec (idVecC n t m)).colHeight c = (if c.val < t then 0 else t) := by
  set h := if c.val < t then 0 else t
  have hlt : c.val + h < (n + 3) * t := by
    have := Nat.mul_le_mul_right t (by omega : 3 ≤ n + 3); dsimp [h]; split_ifs <;> omega
  have hres := nonPivotOrderEmb_and_colHeight_eq c h hlt (by
    rw [idVecC_apply_of_lt_three_mul ht ht2 m _ (by dsimp [h]; split_ifs <;> omega)]
    dsimp [h]; split_ifs <;> first | rfl | omega) (by
    rw [card_filter_pivotFinset_idVecC_lt ht ht2 m (by dsimp [h]; split_ifs <;> omega) hlt]
    dsimp [h]; split_ifs <;> omega)
  exact ⟨(congrArg Fin.val hres.1).trans (by dsimp [h]; split_ifs <;> omega), hres.2⟩
/-- The non-empty $(3t) \times (n t - t)$ Ferrers diagram of $v_m \in \mathcal{C}$ (omitting the
$t$ leading height-0 columns before the first pivot), whose leftmost $t$ columns form a $t \times t$
full quasi-pending block (Section 3.1, line 457). -/
def nonEmptyDiagramC (n t : ℕ) (m : Fin 8) : RectFerrersDiagram (3 * t) (n * t - t) :=
  (ferrersDiagramOfVec (idVecC n t m)).clampShift (3 * t) (n * t - t) t
theorem hasQuasiPendingBlock_nonEmptyDiagramC (hn : 4 ≤ n) (ht : Even t) (ht2 : 2 ≤ t)
    (m : Fin 8) : (nonEmptyDiagramC n t m).HasQuasiPendingBlock t t := by
  have hwt := binWeight_idVecC hn ht ht2 m; have hadd := Nat.add_mul n 3 t
  have hnt : 4 * t ≤ n * t := Nat.mul_le_mul_right t hn
  have hcol (c : Fin (n * t - t)) (hc : c.val < t) : (nonEmptyDiagramC n t m).colHeight c = t := by
    have hlt : t + c.val < (n + 3) * t - binWeight (idVecC n t m) := by omega
    simp only [nonEmptyDiagramC, RectFerrersDiagram.colHeight_clampShift, hlt, ↓reduceDIte]
    rw [(nonPivotOrderEmb_and_colHeight_idVecC_of_lt ht ht2 m ⟨t + c.val, hlt⟩
      (by dsimp; omega)).2]; dsimp; split_ifs <;> omega
  refine RectFerrersDiagram.hasQuasiPendingBlock_of_colHeight_le (by omega) (by omega)
    (fun c hc ↦ (hcol c hc).le) ⟨⟨0, by omega⟩, by dsimp; omega,
      (hcol ⟨0, by omega⟩ (by dsimp; omega)).ge⟩
theorem hasQuasiPendingBlock_ferrersDiagramOfVec_idVecC (hn : 4 ≤ n) (ht : Even t) (ht2 : 2 ≤ t)
    (m : Fin 8) : (ferrersDiagramOfVec (idVecC n t m)).HasQuasiPendingBlock t (2 * t) := by
  have hwt := binWeight_idVecC hn ht ht2 m; have hadd := Nat.add_mul n 3 t
  have hnt : 4 * t ≤ n * t := Nat.mul_le_mul_right t hn
  refine RectFerrersDiagram.hasQuasiPendingBlock_of_colHeight_le (by omega) (by omega)
    (fun c hc ↦ by rw [(nonPivotOrderEmb_and_colHeight_idVecC_of_lt ht ht2 m c hc).2]; split_ifs <;>
      omega) ⟨⟨t, by omega⟩, by dsimp; omega, by
        rw [(nonPivotOrderEmb_and_colHeight_idVecC_of_lt ht ht2 m ⟨t, by omega⟩
          (by dsimp; omega)).2]; dsimp; split_ifs <;> omega⟩
/-- The 4 half-block height multipliers in $\{2, 3, 4, 5, 6\}^4$ for the first $4a = 2t$ columns of
the residual diagram $\mathcal{F}_m$ ($m \in \text{Fin } 8$; Section 3.2.2, lines 695–760). -/
def patternResidualHeightC : Fin 8 → Fin 4 → ℕ
  | 0 => ![3, 4, 5, 6] | 1 => ![2, 3, 5, 6] | 2 => ![2, 4, 4, 6] | 3 => ![2, 4, 5, 5]
  | 4 => ![3, 3, 5, 5] | 5 => ![3, 4, 4, 5] | 6 => ![3, 3, 4, 6] | 7 => ![2, 3, 4, 5]
private lemma patternResidualHeightC_le_six (m : Fin 8) (k : Fin 4) :
    patternResidualHeightC m k ≤ 6 := by fin_cases m <;> fin_cases k <;> decide
private lemma patternResidualHeightC_mono (m : Fin 8) : Monotone (patternResidualHeightC m) := by
  intro a b hab; fin_cases m <;> fin_cases a <;> fin_cases b <;> revert hab <;> decide
private lemma patternC_at_residual_eq_zero : ∀ (m : Fin 8) (k : Fin 4),
    patternC m ⟨4 + k.val + patternResidualHeightC m k,
      by have := patternResidualHeightC_le_six m k; omega⟩ = 0 := by decide
private lemma card_filter_pivotFinset_patternC : ∀ (m : Fin 8) (k : Fin 4),
    ((pivotFinset (patternC m)).filter
      (· < ⟨4 + k.val + patternResidualHeightC m k,
        by have := patternResidualHeightC_le_six m k; omega⟩)).card =
      patternResidualHeightC m k := by decide
/-- The residual $(3t) \times (n t - 2t)$ Ferrers diagram $\mathcal{F}_m$ ($0 \le m < 8$,
corresponding to $\mathcal{F}_1, \dots, \mathcal{F}_8$ in Section 3.2.2, lines 695–760). -/
def residualDiagramC (n t : ℕ) (m : Fin 8) : RectFerrersDiagram (3 * t) (n * t - 2 * t) where
  colHeight c := if h : 0 < t / 2 ∧ c.val / (t / 2) < 4 then
      (t / 2) * patternResidualHeightC m ⟨c.val / (t / 2), h.2⟩ else 3 * t
  colHeight_le c := by
    split_ifs with h
    · exact (Nat.mul_le_mul_left (t / 2)
        (patternResidualHeightC_le_six m ⟨c.val / (t / 2), h.2⟩)).trans (by omega)
    · exact le_rfl
  colHeight_mono a b hab := by
    have hle : a.val ≤ b.val := Fin.le_def.mp hab; dsimp only; split_ifs with ha hb hb
    · exact Nat.mul_le_mul_left (t / 2)
        (patternResidualHeightC_mono m (Fin.le_def.mpr (Nat.div_le_div_right hle)))
    · exact (Nat.mul_le_mul_left (t / 2)
        (patternResidualHeightC_le_six m ⟨a.val / (t / 2), ha.2⟩)).trans (by omega)
    · exfalso; exact ha ⟨hb.1, lt_of_le_of_lt (Nat.div_le_div_right hle) hb.2⟩
    · exact le_rfl
private lemma colHeight_ferrersDiagramOfVec_baseVecC (hn : 4 ≤ n) (m : Fin 8)
    (c₀ : Fin (2 * (n + 3) - binWeight (baseVecC n m))) (hc₀ : 4 ≤ c₀.val) :
    (ferrersDiagramOfVec (baseVecC n m)).colHeight c₀ =
      if h : c₀.val - 4 < 4 then patternResidualHeightC m ⟨c₀.val - 4, h⟩ else 6 := by
  have hwt := binWeight_baseVecC hn m
  by_cases hlt4 : c₀.val - 4 < 4
  · simp only [hlt4, ↓reduceDIte]; set k : Fin 4 := ⟨c₀.val - 4, hlt4⟩
    set h₀ := patternResidualHeightC m k; have h₀_le := patternResidualHeightC_le_six m k
    have hlt14 : c₀.val + h₀ < 14 := by omega
    have hlt_n : c₀.val + h₀ < 2 * (n + 3) := by omega
    have h_eq : (⟨c₀.val + h₀, hlt14⟩ : Fin 14) = ⟨4 + k.val + h₀, by omega⟩ :=
      Fin.ext (by dsimp [k]; omega)
    have hv0 : baseVecC n m ⟨c₀.val + h₀, hlt_n⟩ = 0 := by
      dsimp [baseVecC]; simp only [hlt14, ↓reduceDIte, h_eq]
      exact patternC_at_residual_eq_zero m k
    refine (nonPivotOrderEmb_and_colHeight_eq c₀ h₀ hlt_n hv0 ?_).2
    rw [pivotFinset_def, Finset.filter_filter, filter_map_embed14 hn _ (fun j hj ⟨h1, _⟩ ↦ by
      simp [baseVecC, hj] at h1), Finset.card_map]
    refine (congrArg Finset.card ?_).trans (card_filter_pivotFinset_patternC m k)
    have hk : c₀.val = 4 + k.val := by dsimp [k]; omega
    ext a; simp only [Finset.mem_filter, mem_pivotFinset_iff, Finset.mem_univ, true_and,
      baseVecC_embed14, Fin.lt_def, embed14_val]; omega
  · simp only [hlt4, ↓reduceDIte]
    have hlt_n : c₀.val + 6 < 2 * (n + 3) := by have := c₀.isLt; omega
    have hv0 : baseVecC n m ⟨c₀.val + 6, hlt_n⟩ = 0 := by
      dsimp [baseVecC]; have : ¬ (c₀.val + 6 < 14) := by omega
      simp [this]
    refine (nonPivotOrderEmb_and_colHeight_eq c₀ 6 hlt_n hv0 ?_).2
    rw [show (pivotFinset (baseVecC n m)).filter (· < ⟨c₀.val + 6, hlt_n⟩) =
        pivotFinset (baseVecC n m) by
      ext j; simp only [Finset.mem_filter, mem_pivotFinset_iff, and_iff_left_iff_imp, baseVecC,
        Fin.lt_def]; intro hj1; by_cases hj : j.val < 14 <;> [omega; simp [hj] at hj1],
      ← binWeight_def, hwt]
theorem colHeight_ferrersDiagramOfVec_idVecC_add_two_mul (hn : 4 ≤ n) (ht : Even t) (ht2 : 2 ≤ t)
    (m : Fin 8) (c : Fin (n * t - 2 * t)) :
    (ferrersDiagramOfVec (idVecC n t m)).colHeight
      ⟨2 * t + c.val, by have := binWeight_idVecC hn ht ht2 m; have := Nat.add_mul n 3 t; omega⟩ =
      (residualDiagramC n t m).colHeight c := by
  have ha : 0 < t / 2 := by omega
  have heq_vec := idVecC_eq_extendVec_comp_cast (n := n) ht ht2 m
  have hcol : ∀ (v₁ v₂ : Fin ((n + 3) * t) → Fin 2) (h : v₁ = v₂)
      (k : Fin ((n + 3) * t - binWeight v₁)), (ferrersDiagramOfVec v₁).colHeight k =
        (ferrersDiagramOfVec v₂).colHeight (Fin.cast (by rw [h]) k) := by rintro v₁ _ rfl k; rfl
  rw [hcol _ _ heq_vec, colHeight_ferrersDiagramOfVec_comp_cast]; simp only [Fin.cast_mk]
  set k : Fin ((2 * (n + 3)) * (t / 2) - binWeight (extendVec (t / 2) (baseVecC n m))) :=
    ⟨2 * t + c.val, by
      rw [binWeight_extendVec, binWeight_baseVecC hn m]; have := c.isLt
      have := mul_eq_two_mul_div_two n ht; have := Nat.add_mul n 3 t; obtain ⟨a, rfl⟩ := ht; omega⟩
  rw [(nonPivotOrderEmb_and_colHeight_extendVec (t / 2) (baseVecC n m) k).2]
  have hdiv : (2 * t + c.val) / (t / 2) = 4 + c.val / (t / 2) := by
    rw [show 2 * t + c.val = c.val + 4 * (t / 2) by obtain ⟨a, rfl⟩ := ht; omega,
      Nat.add_mul_div_right _ _ ha, Nat.add_comm]
  rw [colHeight_ferrersDiagramOfVec_baseVecC hn m ⟨k.val / (t / 2), (Nat.div_lt_iff_lt_mul ha).mpr
    (by rw [Nat.sub_mul, Nat.mul_comm (binWeight (baseVecC n m)), ← binWeight_extendVec]
        exact k.isLt)⟩
    (by change 4 ≤ (2 * t + c.val) / (t / 2); rw [hdiv]; exact Nat.le_add_right 4 _)]
  dsimp [residualDiagramC, k]; simp only [hdiv, Nat.add_sub_cancel_left]
  by_cases hlt4 : c.val / (t / 2) < 4 <;> simp [ha, hlt4]; obtain ⟨a, rfl⟩ := ht; omega
theorem dropLeftCols_nonEmptyDiagramC (hn : 4 ≤ n) (ht : Even t) (ht2 : 2 ≤ t) (m : Fin 8) :
    ((nonEmptyDiagramC n t m).dropLeftCols t).castDim rfl (by omega) = residualDiagramC n t m := by
  have hwt := binWeight_idVecC hn ht ht2 m; have hadd := Nat.add_mul n 3 t
  refine RectFerrersDiagram.ext (funext fun c ↦ ?_)
  have hlt : t + (t + c.val) < (n + 3) * t - binWeight (idVecC n t m) := by omega
  simp only [RectFerrersDiagram.colHeight_castDim, RectFerrersDiagram.colHeight_dropLeftCols,
    nonEmptyDiagramC, RectFerrersDiagram.colHeight_clampShift, Fin.val_cast, hlt, ↓reduceDIte]
  rw [show (⟨t + (t + c.val), hlt⟩ : Fin ((n + 3) * t - binWeight (idVecC n t m))) =
      ⟨2 * t + c.val, by omega⟩ from Fin.ext (by dsimp; omega),
    colHeight_ferrersDiagramOfVec_idVecC_add_two_mul hn ht ht2 m c]
  exact min_eq_right ((residualDiagramC n t m).colHeight_le c)
/-! ### 5. Theorem 3.1: Construction of $\mathscr{D}$ -/
lemma identifyingVec_liftSubspace_eq_idVecA
    (A : Matrix (Fin (3 * t)) (Fin ((n + 3) * t - 3 * t)) F) :
    identifyingVec (liftSubspace (n := (n + 3) * t) A) = idVecA n t := by
  have hk : 3 * t ≤ (n + 3) * t := Nat.mul_le_mul_right t (by omega)
  have hrref : IsRREF (liftMatrix (n := (n + 3) * t) A) (Fin.castLEOrderEmb hk) :=
    ⟨fun i ↦ by rw [liftMatrix_apply]; simp [i.isLt],
     fun i j hj ↦ by
       have hlt : j.val < 3 * t := lt_trans hj i.isLt; have hne : i.val ≠ j.val := ne_of_gt hj
       rw [liftMatrix_apply]; simp [hlt, hne],
     fun r i hne ↦ by rw [liftMatrix_apply]; simp [i.isLt, Fin.val_ne_of_ne hne]⟩
  apply binVec_ext_of_pivotFinset; rw [liftSubspace_def, hrref.pivotFinset_identifyingVec_eq]
  ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.castLEOrderEmb_apply,
    Fin.castLE, mem_pivotFinset_iff, idVecA, Fin.ext_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi]; simp [i.isLt],
    fun h ↦ ⟨⟨j.val, by split_ifs at h with hlt <;> [exact hlt; contradiction]⟩, rfl⟩⟩
/-- Combines a $t \times 2t$ top-left quasi-pending block matrix `B` and a $3t \times (n t - 2t)$
residual Ferrers diagram matrix `R` into a matrix for `w`. -/
def combineQuasiPendingMatrix {w : Fin ((n + 3) * t) → Fin 2} (B : Matrix (Fin t) (Fin (2 * t)) F)
    (R : Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F) :
    Matrix (Fin (binWeight w)) (Fin ((n + 3) * t - binWeight w)) F :=
  fun r c ↦ if hc : c.val < 2 * t then if hr : r.val < t then B ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
    else if h : r.val < 3 * t ∧ c.val - 2 * t < n * t - 2 * t then
      R ⟨r.val, h.1⟩ ⟨c.val - 2 * t, h.2⟩ else 0
/-- Places a $t \times t$ matrix `N` in columns $t \le c < 2t$ of a $t \times 2t$ matrix, with $0$
in the $t$ leading height-0 columns $0 \le c < t$. -/
def padLeftZeroMatrix (N : Matrix (Fin t) (Fin t) F) : Matrix (Fin t) (Fin (2 * t)) F :=
  fun r c ↦ if hc : t ≤ c.val then N r ⟨c.val - t, by omega⟩ else 0
@[simp] lemma quasiPendingSubmatrix_combineQuasiPendingMatrix {w : Fin ((n + 3) * t) → Fin 2}
    (hn : 2 ≤ n) (hw : binWeight w = 3 * t) (B : Matrix (Fin t) (Fin (2 * t)) F)
    (R : Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F) :
    quasiPendingSubmatrix t (2 * t) (combineQuasiPendingMatrix (w := w) B R) = B := by
  have hnt : 2 * t ≤ n * t := Nat.mul_le_mul_right t hn; have hadd := Nat.add_mul n 3 t
  ext r c; rw [quasiPendingSubmatrix_apply (by omega) (by omega)]
  dsimp [combineQuasiPendingMatrix, Fin.castLE]; simp [c.isLt, r.isLt]
private lemma rank_eq_of_shift_cols {r₁ c₁ c₂ : ℕ} (k : ℕ) (hk : k + c₂ = c₁)
    (M₁ : Matrix (Fin r₁) (Fin c₁) F) (M₂ : Matrix (Fin r₁) (Fin c₂) F)
    (h0 : ∀ r (c : Fin c₁), c.val < k → M₁ r c = 0)
    (hshift : ∀ r (c : Fin c₂), M₁ r ⟨k + c.val, by omega⟩ = M₂ r c) : M₁.rank = M₂.rank := by
  have hrk {r c : ℕ} (M : Matrix (Fin r) (Fin c) F) :
      M.rank = Module.finrank F (LinearMap.range M.vecMulLinear) := by
    rw [← Matrix.rank_transpose]; change Module.finrank F (LinearMap.range Mᵀ.mulVecLin) = _
    rw [Matrix.mulVecLin_transpose]
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker M₁.vecMulLinear
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker M₂.vecMulLinear
  rw [← hrk] at hrn₁ hrn₂
  have hker : LinearMap.ker M₁.vecMulLinear = LinearMap.ker M₂.vecMulLinear := by
    ext u; rw [LinearMap.mem_ker, LinearMap.mem_ker]; change u ᵥ* M₁ = 0 ↔ u ᵥ* M₂ = 0
    refine ⟨fun h ↦ funext fun c ↦ by
      simpa [Matrix.vecMul, dotProduct, hshift] using congr_fun h ⟨k + c.val, by omega⟩,
      fun h ↦ funext fun c ↦ ?_⟩
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    by_cases hc : c.val < k
    · exact Finset.sum_eq_zero fun r _ ↦ by simp [h0 r c hc]
    · rw [show (∑ r : Fin r₁, u r * M₁ r c) = (u ᵥ* M₂) ⟨c.val - k, by omega⟩ by
        simp only [Matrix.vecMul, dotProduct, ← hshift]
        exact Finset.sum_congr rfl fun r _ ↦ by congr 2; ext; dsimp; omega, h, Pi.zero_apply]
  rw [hker] at hrn₁; omega
@[simp] theorem rank_padLeftZeroMatrix_sub (N₁ N₂ : Matrix (Fin t) (Fin t) F) :
    (padLeftZeroMatrix N₁ - padLeftZeroMatrix N₂).rank = (N₁ - N₂).rank :=
  rank_eq_of_shift_cols t (two_mul t).symm _ _
    (fun _ c hc ↦ by simp [padLeftZeroMatrix, not_le.mpr hc])
    (fun _ c ↦ by simp [padLeftZeroMatrix])
@[simp] theorem rankDist_combineQuasiPendingMatrix {w : Fin ((n + 3) * t) → Fin 2} (hn : 2 ≤ n)
    (hw : binWeight w = 3 * t) (B : Matrix (Fin t) (Fin (2 * t)) F)
    (R₁ R₂ : Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F) :
    rankDist (combineQuasiPendingMatrix (w := w) B R₁)
      (combineQuasiPendingMatrix (w := w) B R₂) = rankDist R₁ R₂ := by
  have hadd := Nat.add_mul n 3 t; have hnt : 2 * t ≤ n * t := Nat.mul_le_mul_right t hn
  let R₁' : Matrix (Fin (binWeight w)) (Fin (n * t - 2 * t)) F := R₁.submatrix (Fin.cast hw) id
  let R₂' : Matrix (Fin (binWeight w)) (Fin (n * t - 2 * t)) F := R₂.submatrix (Fin.cast hw) id
  refine (rank_eq_of_shift_cols (2 * t) (by omega) _ (R₁' - R₂')
    (fun r c hc ↦ by dsimp [combineQuasiPendingMatrix]; simp [hc]) (fun r c ↦ ?_)).trans
    (Matrix.rank_submatrix (R₁ - R₂) (Fin.castOrderIso hw).toEquiv (Equiv.refl _))
  dsimp [R₁', R₂', combineQuasiPendingMatrix, Fin.cast]
  have hnot : ¬ (2 * t + c.val < 2 * t) := by omega
  have hr3 : r.val < 3 * t := by omega
  simp [hnot, hr3]
theorem combineQuasiPendingMatrix_injective {w : Fin ((n + 3) * t) → Fin 2} (hn : 2 ≤ n)
    (hw : binWeight w = 3 * t) (B : Matrix (Fin t) (Fin (2 * t)) F) :
    Function.Injective (combineQuasiPendingMatrix (w := w) B) := by
  have hadd := Nat.add_mul n 3 t; have hnt : 2 * t ≤ n * t := Nat.mul_le_mul_right t hn
  intro R₁ R₂ h; ext r c
  have hval := congr_fun (congr_fun h ⟨r.val, by omega⟩) ⟨2 * t + c.val, by omega⟩
  dsimp [combineQuasiPendingMatrix] at hval
  have hnot : ¬ (2 * t + c.val < 2 * t) := by omega
  have hcond : r.val < 3 * t ∧ 2 * t + c.val - 2 * t < n * t - 2 * t := ⟨r.isLt, by omega⟩
  simpa [hnot, hcond] using hval
lemma combineQuasiPendingMatrix_mem_matrixSpace_idVecB {v : Fin n → Fin 2}
    (_hv : v ∈ weightTwoVectors n) (B : Matrix (Fin t) (Fin (2 * t)) F)
    {R : Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F}
    (hR : R ∈ (residualDiagramOfVecB n t v).matrixSpace F) :
    combineQuasiPendingMatrix (w := idVecB n t v) B R ∈
      (ferrersDiagramOfVec (idVecB n t v)).matrixSpace F := by
  rw [RectFerrersDiagram.mem_matrixSpace_iff]; intro r c hrc; dsimp [combineQuasiPendingMatrix]
  by_cases hc : c.val < 2 * t
  · have hcol := (nonPivotOrderEmb_and_colHeight_idVecB_of_lt v c hc).2
    have hnot : ¬ (r.val < t) := by omega
    simp [hc, hnot]
  · simp only [hc, ↓reduceDIte]; split_ifs with h
    · refine hR ⟨r.val, h.1⟩ ⟨c.val - 2 * t, h.2⟩ ?_
      have hlt : 2 * t + (c.val - 2 * t) < (n + 3) * t - binWeight (idVecB n t v) := by
        have := c.isLt; omega
      simp only [residualDiagramOfVecB, RectFerrersDiagram.colHeight_clampShift, hlt, ↓reduceDIte]
      have heq : (⟨2 * t + (c.val - 2 * t), hlt⟩ :
          Fin ((n + 3) * t - binWeight (idVecB n t v))) = c := Fin.ext (by dsimp; omega)
      rw [heq]; exact (min_le_right _ _).trans hrc
    · rfl
lemma combineQuasiPendingMatrix_mem_matrixSpace_idVecC (hn : 4 ≤ n) (ht : Even t) (ht2 : 2 ≤ t)
    (m : Fin 8) (N : Matrix (Fin t) (Fin t) F) {R : Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F}
    (hR : R ∈ (residualDiagramC n t m).matrixSpace F) :
    combineQuasiPendingMatrix (w := idVecC n t m) (padLeftZeroMatrix N) R ∈
      (ferrersDiagramOfVec (idVecC n t m)).matrixSpace F := by
  have hwt := binWeight_idVecC hn ht ht2 m; have hadd := Nat.add_mul n 3 t
  rw [RectFerrersDiagram.mem_matrixSpace_iff]; intro r c hrc; dsimp [combineQuasiPendingMatrix]
  by_cases hc : c.val < 2 * t
  · simp only [hc, ↓reduceDIte]; by_cases hct : c.val < t
    · have hnot : ¬ (t ≤ c.val) := by omega
      split_ifs <;> simp [padLeftZeroMatrix, hnot]
    · have hcol := (nonPivotOrderEmb_and_colHeight_idVecC_of_lt ht ht2 m c hc).2
      have hnot : ¬ (r.val < t) := by simp [hct] at hcol; omega
      simp [hnot]
  · simp only [hc, ↓reduceDIte]; split_ifs with h
    · refine hR ⟨r.val, h.1⟩ ⟨c.val - 2 * t, h.2⟩ ?_
      rw [← colHeight_ferrersDiagramOfVec_idVecC_add_two_mul hn ht ht2 m ⟨c.val - 2 * t, h.2⟩]
      rwa [show (⟨2 * t + (c.val - 2 * t), by omega⟩ :
          Fin ((n + 3) * t - binWeight (idVecC n t m))) = c from Fin.ext (by dsimp; omega)]
    · rfl
/-- The first code component $\mathscr{A}$: the lifted $[3t \times n t, 2t]_q$ MRD code on
$\mathrm{idVecA}(n, t)$ (Section 3.1, line 462). -/
def codeA (D_A : Set (Matrix (Fin (3 * t)) (Fin ((n + 3) * t - 3 * t)) F)) :
    Set (Submodule F (Fin ((n + 3) * t) → F)) := liftedCode D_A
/-- The second code component $\mathscr{B} = \bigcup_{i=1}^s \bigcup_{v \in P_i}
\mathrm{echelonLiftedCode}(w_v, (M_i \mid D_B(v)))$ (Section 3.1, line 462). -/
def codeB (t : ℕ) (P : Fin s → Finset (Fin n → Fin 2)) (M : Fin s → Matrix (Fin t) (Fin (2 * t)) F)
    (D_B : (Fin n → Fin 2) → Set (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F)) :
    Set (Submodule F (Fin ((n + 3) * t) → F)) :=
  ⋃ (i : Fin s) (v ∈ P i), echelonLiftedCode (idVecB n t v)
    (combineQuasiPendingMatrix (w := idVecB n t v) (M i) '' D_B v)
/-- The third code component $\mathscr{C} = \bigcup_{v_m \in \mathcal{C}}
\mathrm{echelonLiftedCode}(v_m, (0 \mid N_m \mid D_C(m)))$ (Section 3.1, line 462). -/
def codeC (n t q : ℕ) (N : Fin 8 → Matrix (Fin t) (Fin t) F)
    (D_C : Fin 8 → Set (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F)) :
    Set (Submodule F (Fin ((n + 3) * t) → F)) :=
  ⋃ m ∈ classCIndices q t, echelonLiftedCode (idVecC n t m)
    (combineQuasiPendingMatrix (w := idVecC n t m) (padLeftZeroMatrix (N m)) '' D_C m)
/-- The combined constant-dimension code $\mathscr{D} = \mathscr{A} \cup \mathscr{B} \cup
\mathscr{C}$ of Theorem 3.1 (`\label{theo1}`, Section 3.1, line 462). -/
def constructedCodeD (n t q : ℕ) (D_A : Set (Matrix (Fin (3 * t)) (Fin ((n + 3) * t - 3 * t)) F))
    (P : Fin s → Finset (Fin n → Fin 2)) (M : Fin s → Matrix (Fin t) (Fin (2 * t)) F)
    (D_B : (Fin n → Fin 2) → Set (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F))
    (N : Fin 8 → Matrix (Fin t) (Fin t) F)
    (D_C : Fin 8 → Set (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F)) :
    Set (Submodule F (Fin ((n + 3) * t) → F)) :=
  codeA D_A ∪ codeB t P M D_B ∪ codeC n t q N D_C
section Theorem3_1
variable {P : Fin s → Finset (Fin n → Fin 2)} {M : Fin s → Matrix (Fin t) (Fin (2 * t)) F}
  {D_B : (Fin n → Fin 2) → Set (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F)}
  {N : Fin 8 → Matrix (Fin t) (Fin t) F}
  {D_C : Fin 8 → Set (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F)}
/-- **Theorem 3.1 (`\label{theo1}`, part 1)**: $\mathscr{D} = \mathscr{A} \cup \mathscr{B} \cup
\mathscr{C}$ is a constant-dimension-$3t$ subspace code containing a lifted MRD code. -/
theorem isConstantDimCode_constructedCodeD (hn : 4 ≤ n) (ht : Even t) (ht2 : 2 ≤ t) (q : ℕ)
    {D_A : Submodule F (Matrix (Fin (3 * t)) (Fin ((n + 3) * t - 3 * t)) F)}
    (hD_A : IsLinearMRDCode F (2 * t) D_A) (hP : IsWeightTwoPartition n s c P)
    (M : Fin s → Matrix (Fin t) (Fin (2 * t)) F)
    (D_B : (Fin n → Fin 2) → Set (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F))
    (N : Fin 8 → Matrix (Fin t) (Fin t) F)
    (D_C : Fin 8 → Set (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F)) :
    SubspaceCode.IsConstantDimCode (3 * t) (constructedCodeD n t q (D_A : Set _) P M D_B N D_C) ∧
    ContainsLiftedMRDCode F (3 * t) (2 * t)
      (constructedCodeD n t q (D_A : Set _) P M D_B N D_C) := by
  have hk : 3 * t ≤ (n + 3) * t := Nat.mul_le_mul_right t (by omega)
  refine ⟨?_, ⟨D_A, hD_A, fun U hU ↦ Or.inl (Or.inl hU)⟩⟩; rintro U ((hA | hB) | hC)
  · exact isConstantDimCode_liftedCode hk _ U hA
  · simp only [codeB, Set.mem_iUnion, mem_echelonLiftedCode_iff, Set.mem_image] at hB
    rcases hB with ⟨i, v, hv, _, _, rfl⟩
    rw [finrank_echelonLift, binWeight_idVecB (hP.subset i hv)]
  · simp only [codeC, Set.mem_iUnion, mem_echelonLiftedCode_iff, Set.mem_image] at hC
    rcases hC with ⟨m, _, _, _, rfl⟩; rw [finrank_echelonLift, binWeight_idVecC hn ht ht2 m]
private lemma subspaceDist_echelonLift_combine_ge (hn : 4 ≤ n)
    {w₁ w₂ : Fin ((n + 3) * t) → Fin 2} (hw₁ : binWeight w₁ = 3 * t) (hw₂ : binWeight w₂ = 3 * t)
    {B₁ B₂ : Matrix (Fin t) (Fin (2 * t)) F}
    {R₁ R₂ : Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F}
    (hA₁ : combineQuasiPendingMatrix B₁ R₁ ∈ (ferrersDiagramOfVec w₁).matrixSpace F)
    (hA₂ : combineQuasiPendingMatrix B₂ R₂ ∈ (ferrersDiagramOfVec w₂).matrixSpace F)
    (hpiv : ∀ (i₁ : Fin (binWeight w₁)) (i₂ : Fin (binWeight w₂)),
      i₁.val = i₂.val → i₁.val < t → (pivotOrderEmb w₁ i₁).val = (pivotOrderEmb w₂ i₂).val)
    (hnon : ∀ (c₁ : Fin ((n + 3) * t - binWeight w₁)) (c₂ : Fin ((n + 3) * t - binWeight w₂)),
      c₁.val = c₂.val → c₁.val < 2 * t →
        (nonPivotOrderEmb w₁ c₁).val = (nonPivotOrderEmb w₂ c₂).val ∧
        (ferrersDiagramOfVec w₁).colHeight c₁ ≤ t ∧ (ferrersDiagramOfVec w₂).colHeight c₂ ≤ t)
    (hbound : 4 * t ≤ hammingDist w₁ w₂ + 2 * (B₁ - B₂).rank) :
    4 * t ≤ SubspaceCode.subspaceDist (echelonLift w₁ (combineQuasiPendingMatrix B₁ R₁))
      (echelonLift w₂ (combineQuasiPendingMatrix B₂ R₂)) := by
  have hnt : 4 * t ≤ n * t := Nat.mul_le_mul_right t hn; have hadd := Nat.add_mul n 3 t
  have hm₁ : t ≤ binWeight w₁ := by omega
  have hm₂ : t ≤ binWeight w₂ := by omega
  have hn₁ : 2 * t ≤ (n + 3) * t - binWeight w₁ := by omega
  have hn₂ : 2 * t ≤ (n + 3) * t - binWeight w₂ := by omega
  have hqp := hammingDist_add_two_mul_rank_quasiPendingSubmatrix_le_subspaceDist hA₁ hA₂
    hm₁ hm₂ hn₁ hn₂ (fun r ↦ Fin.ext (hpiv _ _ rfl r.isLt))
    (fun c ↦ Fin.ext (hnon _ _ rfl c.isLt).1)
    (fun c ↦ (hnon _ (Fin.castLE hn₂ c) rfl c.isLt).2.1)
    (fun c ↦ (hnon (Fin.castLE hn₁ c) _ rfl c.isLt).2.2)
  rw [quasiPendingSubmatrix_combineQuasiPendingMatrix (by omega) hw₁,
    quasiPendingSubmatrix_combineQuasiPendingMatrix (by omega) hw₂] at hqp; omega
private lemma cross_hammingDist_identifyingVec (hn : 4 ≤ n) (ht : Even t) (ht2 : 2 ≤ t) (q : ℕ)
    {D_A : Set (Matrix (Fin (3 * t)) (Fin ((n + 3) * t - 3 * t)) F)}
    (hP : IsWeightTwoPartition n s c P)
    (hD_B_sub : ∀ v ∈ weightTwoVectors n,
      D_B v ⊆ ((residualDiagramOfVecB n t v).matrixSpace F : Set _))
    (hD_C_sub : ∀ m ∈ classCIndices q t,
      D_C m ⊆ ((residualDiagramC n t m).matrixSpace F : Set _)) :
    (∀ X ∈ codeA D_A, ∀ Y ∈ codeB t P M D_B,
      4 * t ≤ hammingDist (identifyingVec X) (identifyingVec Y)) ∧
    (∀ X ∈ codeA D_A, ∀ Y ∈ codeC n t q N D_C,
      4 * t ≤ hammingDist (identifyingVec X) (identifyingVec Y)) ∧
    (∀ X ∈ codeB t P M D_B, ∀ Y ∈ codeC n t q N D_C,
      4 * t ≤ hammingDist (identifyingVec X) (identifyingVec Y)) := by
  have hA {U} (hU : U ∈ codeA D_A) : identifyingVec U = idVecA n t := by
    rcases hU with ⟨A, _, rfl⟩; exact identifyingVec_liftSubspace_eq_idVecA A
  have hB {U} (hU : U ∈ codeB t P M D_B) :
      ∃ v ∈ weightTwoVectors n, identifyingVec U = idVecB n t v := by
    simp only [codeB, Set.mem_iUnion, mem_echelonLiftedCode_iff, Set.mem_image] at hU
    rcases hU with ⟨i, v, hv, _, ⟨R, hR, rfl⟩, rfl⟩; have hv2 := hP.subset i hv
    exact ⟨v, hv2, identifyingVec_echelonLift _
      (combineQuasiPendingMatrix_mem_matrixSpace_idVecB hv2 (M i) (hD_B_sub v hv2 hR))⟩
  have hC {U} (hU : U ∈ codeC n t q N D_C) :
      ∃ m ∈ classCIndices q t, identifyingVec U = idVecC n t m := by
    simp only [codeC, Set.mem_iUnion, mem_echelonLiftedCode_iff, Set.mem_image] at hU
    rcases hU with ⟨m, hm, _, ⟨R, hR, rfl⟩, rfl⟩
    exact ⟨m, hm, identifyingVec_echelonLift _
      (combineQuasiPendingMatrix_mem_matrixSpace_idVecC hn ht ht2 m (N m) (hD_C_sub m hm hR))⟩
  refine ⟨fun X hX Y hY ↦ ?_, fun X hX Y hY ↦ ?_, fun X hX Y hY ↦ ?_⟩
  · rcases hB hY with ⟨v, hv, hYv⟩; rw [hA hX, hYv, hammingDist_idVecA_idVecB hv]
  · rcases hC hY with ⟨m, _, hYm⟩; rw [hA hX, hYm, hammingDist_idVecA_idVecC hn ht ht2 m]
  · rcases hB hX with ⟨v, _, hXv⟩; rcases hC hY with ⟨m, _, hYm⟩
    rw [hXv, hYm]; exact hammingDist_idVecB_idVecC_ge hn ht ht2 v m
/-- **Theorem 3.1 (`\label{theo1}`, minimum subspace distance $4t$)**: every pair of distinct
subspaces in $\mathscr{D} = \mathscr{A} \cup \mathscr{B} \cup \mathscr{C}$ has subspace distance at
least $4t$. -/
theorem isMinDistCode_constructedCodeD (hn : 4 ≤ n) (ht : Even t) (ht2 : 2 ≤ t) (q : ℕ)
    {D_A : Set (Matrix (Fin (3 * t)) (Fin ((n + 3) * t - 3 * t)) F)}
    (hD_A_dist : ∀ A ∈ D_A, ∀ B ∈ D_A, A ≠ B → 2 * t ≤ rankDist A B)
    (hP : IsWeightTwoPartition n s c P) (hM : ∀ i j : Fin s, i ≠ j → t ≤ (M i - M j).rank)
    (hD_B_sub : ∀ v ∈ weightTwoVectors n,
      D_B v ⊆ ((residualDiagramOfVecB n t v).matrixSpace F : Set _))
    (hD_B_dist : ∀ v ∈ weightTwoVectors n, ∀ R₁ ∈ D_B v, ∀ R₂ ∈ D_B v,
      R₁ ≠ R₂ → 2 * t ≤ rankDist R₁ R₂)
    (hN : ∀ m₁ ∈ classCIndices q t, ∀ m₂ ∈ classCIndices q t, m₁ ≠ m₂ → t ≤ (N m₁ - N m₂).rank)
    (hD_C_sub : ∀ m ∈ classCIndices q t,
      D_C m ⊆ ((residualDiagramC n t m).matrixSpace F : Set _))
    (hD_C_dist : ∀ m ∈ classCIndices q t, ∀ R₁ ∈ D_C m, ∀ R₂ ∈ D_C m,
      R₁ ≠ R₂ → 2 * t ≤ rankDist R₁ R₂) :
    SubspaceCode.IsMinDistCode (4 * t) (constructedCodeD n t q D_A P M D_B N D_C) := by
  have hk : 3 * t ≤ (n + 3) * t := Nat.mul_le_mul_right t (by omega)
  obtain ⟨hAB, hAC, hBC⟩ := cross_hammingDist_identifyingVec (M := M) (N := N)
    hn ht ht2 q hP hD_B_sub hD_C_sub
  rintro X ((hXA | hXB) | hXC) Y ((hYA | hYB) | hYC) hne
  · rw [show 4 * t = 2 * (2 * t) by ring]
    exact isMinDistCode_liftedCode hk hD_A_dist X hXA Y hYA hne
  · exact (hAB X hXA Y hYB).trans (hammingDist_identifyingVec_le_subspaceDist X Y)
  · exact (hAC X hXA Y hYC).trans (hammingDist_identifyingVec_le_subspaceDist X Y)
  · rw [SubspaceCode.subspaceDist_comm]
    exact (hAB Y hYA X hXB).trans (hammingDist_identifyingVec_le_subspaceDist Y X)
  · simp only [codeB, Set.mem_iUnion, mem_echelonLiftedCode_iff, Set.mem_image] at hXB hYB
    rcases hXB with ⟨i, u, hu, _, ⟨R₁, hR₁, rfl⟩, rfl⟩
    rcases hYB with ⟨j, v, hv, _, ⟨R₂, hR₂, rfl⟩, rfl⟩
    have hu2 := hP.subset i hu; have hv2 := hP.subset j hv
    have hwt_u := binWeight_idVecB (t := t) hu2; have hwt_v := binWeight_idVecB (t := t) hv2
    by_cases huv : u = v
    · subst huv; have hij : i = j := by
        by_contra hne_ij; exact Finset.disjoint_left.mp (hP.pairwise_disjoint hne_ij) hu hv
      subst hij; rw [subspaceDist_echelonLift_eq_two_mul_rankDist,
        rankDist_combineQuasiPendingMatrix (by omega) hwt_u (M i) R₁ R₂,
        show 4 * t = 2 * (2 * t) by ring]
      exact Nat.mul_le_mul_left 2 (hD_B_dist u hu2 R₁ hR₁ R₂ hR₂ fun h ↦ hne (by rw [h]))
    · refine subspaceDist_echelonLift_combine_ge hn hwt_u hwt_v
        (combineQuasiPendingMatrix_mem_matrixSpace_idVecB hu2 (M i) (hD_B_sub u hu2 hR₁))
        (combineQuasiPendingMatrix_mem_matrixSpace_idVecB hv2 (M j) (hD_B_sub v hv2 hR₂))
        (fun i₁ i₂ heq hlt ↦ by rw [pivotOrderEmb_idVecB_of_lt u i₁ hlt,
          pivotOrderEmb_idVecB_of_lt v i₂ (heq ▸ hlt)]; exact heq)
        (fun c₁ c₂ heq hlt ↦ by
          have h₁ := nonPivotOrderEmb_and_colHeight_idVecB_of_lt u c₁ hlt
          have h₂ := nonPivotOrderEmb_and_colHeight_idVecB_of_lt v c₂ (heq ▸ hlt)
          exact ⟨by rw [h₁.1, h₂.1]; dsimp; omega, h₁.2.le, h₂.2.le⟩) ?_
      by_cases hij : i = j
      · subst hij; rw [hammingDist_idVecB, hP.hammingDist_eq_four i u hu v hv huv]; omega
      · have := Nat.mul_le_mul_left t (two_le_hammingDist_of_mem_weightTwoVectors hu2 hv2 huv)
        have := hM i j hij; rw [hammingDist_idVecB]; omega
  · exact (hBC X hXB Y hYC).trans (hammingDist_identifyingVec_le_subspaceDist X Y)
  · rw [SubspaceCode.subspaceDist_comm]
    exact (hAC Y hYA X hXC).trans (hammingDist_identifyingVec_le_subspaceDist Y X)
  · rw [SubspaceCode.subspaceDist_comm]
    exact (hBC Y hYB X hXC).trans (hammingDist_identifyingVec_le_subspaceDist Y X)
  · simp only [codeC, Set.mem_iUnion, mem_echelonLiftedCode_iff, Set.mem_image] at hXC hYC
    rcases hXC with ⟨m₁, hm₁, _, ⟨R₁, hR₁, rfl⟩, rfl⟩
    rcases hYC with ⟨m₂, hm₂, _, ⟨R₂, hR₂, rfl⟩, rfl⟩
    have hwt₁ := binWeight_idVecC hn ht ht2 m₁; have hwt₂ := binWeight_idVecC hn ht ht2 m₂
    by_cases hm : m₁ = m₂
    · subst hm; rw [subspaceDist_echelonLift_eq_two_mul_rankDist,
        rankDist_combineQuasiPendingMatrix (by omega) hwt₁ (padLeftZeroMatrix (N m₁)) R₁ R₂,
        show 4 * t = 2 * (2 * t) by ring]
      exact Nat.mul_le_mul_left 2 (hD_C_dist m₁ hm₁ R₁ hR₁ R₂ hR₂ fun h ↦ hne (by rw [h]))
    · refine subspaceDist_echelonLift_combine_ge hn hwt₁ hwt₂
        (combineQuasiPendingMatrix_mem_matrixSpace_idVecC hn ht ht2 m₁ (N m₁)
          (hD_C_sub m₁ hm₁ hR₁))
        (combineQuasiPendingMatrix_mem_matrixSpace_idVecC hn ht ht2 m₂ (N m₂)
          (hD_C_sub m₂ hm₂ hR₂))
        (fun i₁ i₂ heq hlt ↦ by rw [pivotOrderEmb_idVecC_of_lt ht ht2 m₁ i₁ hlt,
          pivotOrderEmb_idVecC_of_lt ht ht2 m₂ i₂ (heq ▸ hlt)]; dsimp; omega)
        (fun c₁ c₂ heq hlt ↦ by
          have h₁ := nonPivotOrderEmb_and_colHeight_idVecC_of_lt ht ht2 m₁ c₁ hlt
          have h₂ := nonPivotOrderEmb_and_colHeight_idVecC_of_lt ht ht2 m₂ c₂ (heq ▸ hlt)
          exact ⟨by rw [h₁.1, h₂.1, heq], by rw [h₁.2]; split_ifs <;> omega,
            by rw [h₂.2]; split_ifs <;> omega⟩) ?_
      have := hammingDist_idVecC_ge hn ht ht2 hm; have := hN m₁ hm₁ m₂ hm₂ hm
      rw [rank_padLeftZeroMatrix_sub]; omega
/-- Pairwise disjointness and additive cardinality $|\mathscr{D}| = |\mathscr{A}| + |\mathscr{B}| +
|\mathscr{C}|$ (Section 3.2, line 494). -/
theorem ncard_constructedCodeD [Finite F] (hn : 4 ≤ n) (ht : Even t) (ht2 : 2 ≤ t) (q : ℕ)
    (D_A : Set (Matrix (Fin (3 * t)) (Fin ((n + 3) * t - 3 * t)) F))
    (hP : IsWeightTwoPartition n s c P) (M : Fin s → Matrix (Fin t) (Fin (2 * t)) F)
    (hD_B_sub : ∀ v ∈ weightTwoVectors n,
      D_B v ⊆ ((residualDiagramOfVecB n t v).matrixSpace F : Set _))
    (N : Fin 8 → Matrix (Fin t) (Fin t) F)
    (hD_C_sub : ∀ m ∈ classCIndices q t,
      D_C m ⊆ ((residualDiagramC n t m).matrixSpace F : Set _)) :
    (constructedCodeD n t q D_A P M D_B N D_C).ncard =
      (codeA D_A).ncard + (codeB t P M D_B).ncard + (codeC n t q N D_C).ncard := by
  obtain ⟨hAB, hAC, hBC⟩ := cross_hammingDist_identifyingVec (D_A := D_A) (M := M) (N := N)
    hn ht ht2 q hP hD_B_sub hD_C_sub
  have hdisj {S₁ S₂ : Set (Submodule F (Fin ((n + 3) * t) → F))}
      (h : ∀ X ∈ S₁, ∀ Y ∈ S₂, 4 * t ≤ hammingDist (identifyingVec X) (identifyingVec Y)) :
      Disjoint S₁ S₂ := Set.disjoint_left.mpr fun U h₁ h₂ ↦ by
    have hd := h U h₁ U h₂; rw [hammingDist_self] at hd; omega
  cases nonempty_fintype F
  have hfinA : (codeA D_A).Finite := (Set.toFinite D_A).image liftSubspace
  have hfinB : (codeB t P M D_B).Finite := Set.finite_iUnion fun i ↦ Set.finite_iUnion fun v ↦
    Set.finite_iUnion fun _ ↦ ((Set.toFinite (D_B v)).image _).image _
  have hfinC : (codeC n t q N D_C).Finite := Set.finite_iUnion fun m ↦ Set.finite_iUnion fun _ ↦
    ((Set.toFinite (D_C m)).image _).image _
  rw [constructedCodeD, Set.ncard_union_eq (Disjoint.union_left (hdisj hAC) (hdisj hBC))
    (hfinA.union hfinB) hfinC, Set.ncard_union_eq (hdisj hAB) hfinA hfinB]
/-- **Theorem 3.1 (`\label{theo1}`, complete combined statement)**: $\mathscr{D} = \mathscr{A} \cup
\mathscr{B} \cup \mathscr{C}$ is an $((n + 3)t, 4t, 3t)_q$ constant-dimension code containing the
lifted MRD code $\mathscr{A}$ with $|\mathscr{D}| = |\mathscr{A}| + |\mathscr{B}| +
|\mathscr{C}|$. -/
theorem theorem3_1_constructedCodeD [Finite F] (hn : 4 ≤ n) (ht : Even t) (ht2 : 2 ≤ t) (q : ℕ)
    {D_A : Submodule F (Matrix (Fin (3 * t)) (Fin ((n + 3) * t - 3 * t)) F)}
    (hD_A : IsLinearMRDCode F (2 * t) D_A) (hP : IsWeightTwoPartition n s c P)
    (hM : ∀ i j : Fin s, i ≠ j → t ≤ (M i - M j).rank)
    (hD_B_sub : ∀ v ∈ weightTwoVectors n,
      D_B v ⊆ ((residualDiagramOfVecB n t v).matrixSpace F : Set _))
    (hD_B_dist : ∀ v ∈ weightTwoVectors n, ∀ R₁ ∈ D_B v, ∀ R₂ ∈ D_B v,
      R₁ ≠ R₂ → 2 * t ≤ rankDist R₁ R₂)
    (hN : ∀ m₁ ∈ classCIndices q t, ∀ m₂ ∈ classCIndices q t, m₁ ≠ m₂ → t ≤ (N m₁ - N m₂).rank)
    (hD_C_sub : ∀ m ∈ classCIndices q t,
      D_C m ⊆ ((residualDiagramC n t m).matrixSpace F : Set _))
    (hD_C_dist : ∀ m ∈ classCIndices q t, ∀ R₁ ∈ D_C m, ∀ R₂ ∈ D_C m,
      R₁ ≠ R₂ → 2 * t ≤ rankDist R₁ R₂) :
    SubspaceCode.IsConstantDimCode (3 * t) (constructedCodeD n t q (D_A : Set _) P M D_B N D_C) ∧
    SubspaceCode.IsMinDistCode (4 * t) (constructedCodeD n t q (D_A : Set _) P M D_B N D_C) ∧
    ContainsLiftedMRDCode F (3 * t) (2 * t) (constructedCodeD n t q (D_A : Set _) P M D_B N D_C) ∧
    (constructedCodeD n t q (D_A : Set _) P M D_B N D_C).ncard =
      (codeA (F := F) (n := n) (t := t) (D_A : Set _)).ncard + (codeB t P M D_B).ncard +
        (codeC n t q N D_C).ncard := by
  have h1 := isConstantDimCode_constructedCodeD hn ht ht2 q hD_A hP M D_B N D_C
  have hD_A_dist : ∀ A ∈ (D_A : Set _), ∀ B ∈ (D_A : Set _), A ≠ B → 2 * t ≤ rankDist A B :=
    fun A hA B hB hne ↦ (isLinearMRDCode_iff.mp hD_A).2 (A - B) (D_A.sub_mem hA hB)
      (sub_ne_zero.mpr hne)
  exact ⟨h1.1, isMinDistCode_constructedCodeD hn ht ht2 q hD_A_dist hP hM hD_B_sub hD_B_dist hN
    hD_C_sub hD_C_dist, h1.2, ncard_constructedCodeD hn ht ht2 q _ hP M hD_B_sub N hD_C_sub⟩
end Theorem3_1
end Papers.arxiv_2510_27071

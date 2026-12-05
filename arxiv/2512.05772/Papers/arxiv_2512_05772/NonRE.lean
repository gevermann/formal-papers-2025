module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariami Gamsakhurdia, Matthias Baaz, Anela
   Lolic, "Skolemization and Decidability of the Bernays-Schoenfinkel Class in Goedel Logics",
   arXiv:2512.05772, https://arxiv.org/abs/2512.05772. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05772.Completeness
public import Papers.arxiv_2512_05772.TrakhtenbrotAxioms
import CslibFrontier.Logics.FirstOrder.Raw.FinSat
import CslibFrontier.Logics.FirstOrder.Trakhtenbrot.Undecidability
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Denumerable
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Non-R.E. Gödel Logics and the Baaz–Preining–Zach Characterization Theorem

This module completes the proof of the Baaz–Preining–Zach characterization theorem
(`main.tex:663-669`, Theorem 1) by proving via primitive recursive Trakhtenbrot reductions
(`redCountable` and `redNonIso`) from classical non-finite-satisfiability (`¬RawFormula.FinSat`)
that first-order validity in `G_V` is not recursively enumerable when:

1. `V` is countable and infinite (`not_rePred_valid_of_countable_infinite`), or
2. `0` is not isolated in `V` yet admits a countable neighborhood in `V`
   (`not_rePred_valid_of_countable_nhds_zero`).

Combined with the three recursive enumerability theorems in `Completeness.lean`, this establishes
the full equivalence `rePred_valid_iff`.

## Main results

- `valid_redCountable_iff`: for countable infinite `V`, `Valid V (redCountable φ) ↔ ¬φ.FinSat`.
- `valid_redNonIso_iff`: when `0` is not isolated in `V` and has a countable neighborhood in `V`,
  `Valid V (redNonIso φ) ↔ ¬φ.FinSat`.
- `not_rePred_valid_of_countable_infinite`: `¬REPred (Valid (L := stdLang) V)` for countable
  infinite `V`.
- `not_rePred_valid_of_countable_nhds_zero`: `¬REPred (Valid (L := stdLang) V)` when `0` is not
  isolated in `V` and admits a countable neighborhood in `V`.
- `rePred_valid_iff`: the Baaz–Preining–Zach characterization theorem (`main.tex:663-669`).
-/

public section

namespace Papers.arxiv_2512_05772

open FirstOrder FirstOrder.Language Topology

/-! ### Inorder linear order on binary tree addresses `List Bool` -/

section InorderTreeOrder

/-- Binary tree addresses ordered by inorder traversal (`false` = left, `true` = right). -/
@[ext]
private structure InorderTree where
  bits : List Bool
  deriving DecidableEq

/-- Strict inorder comparison on binary tree addresses. -/
private def inorderLt : List Bool → List Bool → Bool
  | [], true :: _ => true
  | false :: _, [] => true
  | false :: _, true :: _ => true
  | b₁ :: u, b₂ :: v => if b₁ = b₂ then inorderLt u v else false
  | _, _ => false

private theorem inorderLt_irrefl : ∀ w : List Bool, inorderLt w w = false
  | [] => rfl
  | b :: u => by simp [inorderLt, inorderLt_irrefl u]

private theorem inorderLt_asymm :
    ∀ {u v : List Bool}, inorderLt u v = true → inorderLt v u = false
  | [], [], h => by cases h
  | [], true :: _, _ => rfl
  | [], false :: _, h => by cases h
  | false :: _, [], _ => rfl
  | true :: _, [], h => by cases h
  | false :: _, true :: _, _ => rfl
  | true :: _, false :: _, h => by cases h
  | false :: u, false :: v, h => by simpa [inorderLt] using inorderLt_asymm (u := u) (v := v) h
  | true :: u, true :: v, h => by simpa [inorderLt] using inorderLt_asymm (u := u) (v := v) h

private theorem inorderLt_trans :
    ∀ {u v w : List Bool}, inorderLt u v = true → inorderLt v w = true → inorderLt u w = true
  | [], [], _, h1, _ => by cases h1
  | [], true :: _, [], _, h2 => by cases h2
  | [], true :: _, true :: _, _, _ => rfl
  | [], true :: _, false :: _, _, h2 => by cases h2
  | [], false :: _, _, h1, _ => by cases h1
  | false :: _, [], [], _, h2 => by cases h2
  | false :: _, [], true :: _, _, _ => rfl
  | false :: _, [], false :: _, _, h2 => by cases h2
  | true :: _, [], _, h1, _ => by cases h1
  | false :: _, true :: _, [], _, h2 => by cases h2
  | false :: _, true :: _, true :: _, _, _ => rfl
  | false :: _, true :: _, false :: _, _, h2 => by cases h2
  | true :: _, false :: _, _, h1, _ => by cases h1
  | false :: _, false :: _, [], _, _ => rfl
  | false :: _, false :: _, true :: _, _, _ => rfl
  | false :: u, false :: v, false :: w, h1, h2 => by
    simp only [inorderLt, ↓reduceIte] at h1 h2 ⊢
    exact inorderLt_trans h1 h2
  | true :: _, true :: _, [], _, h2 => by cases h2
  | true :: _, true :: _, false :: _, _, h2 => by cases h2
  | true :: u, true :: v, true :: w, h1, h2 => by
    simp only [inorderLt, ↓reduceIte] at h1 h2 ⊢
    exact inorderLt_trans h1 h2

private theorem inorderLt_trichotomy :
    ∀ u v : List Bool, inorderLt u v = true ∨ u = v ∨ inorderLt v u = true
  | [], [] => Or.inr (Or.inl rfl)
  | [], true :: _ => Or.inl rfl
  | [], false :: _ => Or.inr (Or.inr rfl)
  | false :: _, [] => Or.inl rfl
  | true :: _, [] => Or.inr (Or.inr rfl)
  | false :: _, true :: _ => Or.inl rfl
  | true :: _, false :: _ => Or.inr (Or.inr rfl)
  | false :: u, false :: v => by
    rcases inorderLt_trichotomy u v with h | rfl | h
    · exact Or.inl (by simpa [inorderLt] using h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by simpa [inorderLt] using h))
  | true :: u, true :: v => by
    rcases inorderLt_trichotomy u v with h | rfl | h
    · exact Or.inl (by simpa [inorderLt] using h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by simpa [inorderLt] using h))

private theorem inorderLt_append_false : ∀ u : List Bool, inorderLt (u ++ [false]) u = true
  | [] => rfl
  | b :: u => by simpa [inorderLt] using inorderLt_append_false u

private theorem inorderLt_append_true : ∀ u : List Bool, inorderLt u (u ++ [true]) = true
  | [] => rfl
  | b :: u => by simpa [inorderLt] using inorderLt_append_true u

private theorem inorderLt_append_prefix {p : List Bool} :
    ∀ u v : List Bool, inorderLt (p ++ u) (p ++ v) = inorderLt u v := by
  induction p with
  | nil => intro _ _; rfl
  | cons b p ih => intro u v; simp [inorderLt, ih]

private theorem inorderLt_append_false_prefix {w u : List Bool} (h : w ++ [false] <+: u) :
    inorderLt u w = true := by
  rcases h with ⟨rest, rfl⟩
  rw [List.append_assoc, List.singleton_append]
  simpa [inorderLt] using inorderLt_append_prefix (p := w) (false :: rest) []

private theorem inorderLt_append_true_prefix {w u : List Bool} (h : w ++ [true] <+: u) :
    inorderLt w u = true := by
  rcases h with ⟨rest, rfl⟩
  rw [List.append_assoc, List.singleton_append]
  simpa [inorderLt] using inorderLt_append_prefix (p := w) [] (true :: rest)

private theorem inorderLt_cases :
    ∀ {w₁ w₂ : List Bool}, inorderLt w₁ w₂ = true →
      ∃ p : List Bool,
        (w₁ = p ∧ ∃ v, w₂ = p ++ true :: v) ∨
        ((∃ u, w₁ = p ++ false :: u) ∧ w₂ = p) ∨
        ((∃ u, w₁ = p ++ false :: u) ∧ (∃ v, w₂ = p ++ true :: v))
  | [], true :: v, _ => ⟨[], Or.inl ⟨rfl, v, rfl⟩⟩
  | false :: u, [], _ => ⟨[], Or.inr (Or.inl ⟨⟨u, rfl⟩, rfl⟩)⟩
  | false :: u, true :: v, _ => ⟨[], Or.inr (Or.inr ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩)⟩
  | false :: u, false :: v, h => by
    simp only [inorderLt, ↓reduceIte] at h
    rcases inorderLt_cases h with ⟨p, ⟨h1, v', h2⟩ | ⟨⟨u', h1⟩, h2⟩ |
        ⟨⟨u', h1⟩, ⟨v', h2⟩⟩⟩
    · exact ⟨false :: p, Or.inl ⟨congrArg _ h1, v', by simp [h2]⟩⟩
    · exact ⟨false :: p, Or.inr (Or.inl ⟨⟨u', by simp [h1]⟩, congrArg _ h2⟩)⟩
    · exact ⟨false :: p, Or.inr (Or.inr ⟨⟨u', by simp [h1]⟩, ⟨v', by simp [h2]⟩⟩)⟩
  | true :: u, true :: v, h => by
    simp only [inorderLt, ↓reduceIte] at h
    rcases inorderLt_cases h with ⟨p, ⟨h1, v', h2⟩ | ⟨⟨u', h1⟩, h2⟩ |
        ⟨⟨u', h1⟩, ⟨v', h2⟩⟩⟩
    · exact ⟨true :: p, Or.inl ⟨congrArg _ h1, v', by simp [h2]⟩⟩
    · exact ⟨true :: p, Or.inr (Or.inl ⟨⟨u', by simp [h1]⟩, congrArg _ h2⟩)⟩
    · exact ⟨true :: p, Or.inr (Or.inr ⟨⟨u', by simp [h1]⟩, ⟨v', by simp [h2]⟩⟩)⟩
  | [], [], h => by cases h
  | [], false :: _, h => by cases h
  | true :: _, [], h => by cases h
  | true :: _, false :: _, h => by cases h

private theorem inorderLt_dense :
    ∀ {u v : List Bool}, inorderLt u v = true →
      ∃ w : List Bool, inorderLt u w = true ∧ inorderLt w v = true
  | [], true :: r, _ => ⟨true :: (r ++ [false]), rfl, by
      simpa [inorderLt] using inorderLt_append_false r⟩
  | false :: r, [], _ => ⟨false :: (r ++ [true]), by
      simpa [inorderLt] using inorderLt_append_true r, rfl⟩
  | false :: _, true :: _, _ => ⟨[], rfl, rfl⟩
  | false :: u, false :: v, h => by
    obtain ⟨w, hw1, hw2⟩ := inorderLt_dense (by simpa [inorderLt] using h)
    exact ⟨false :: w, by simpa [inorderLt] using hw1, by simpa [inorderLt] using hw2⟩
  | true :: u, true :: v, h => by
    obtain ⟨w, hw1, hw2⟩ := inorderLt_dense (by simpa [inorderLt] using h)
    exact ⟨true :: w, by simpa [inorderLt] using hw1, by simpa [inorderLt] using hw2⟩
  | [], [], h => by cases h
  | [], false :: _, h => by cases h
  | true :: _, [], h => by cases h
  | true :: _, false :: _, h => by cases h

private local instance instLinearOrderInorderTree : LinearOrder InorderTree where
  le a b := a = b ∨ inorderLt a.bits b.bits = true
  lt a b := inorderLt a.bits b.bits = true
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (inorderLt_trans hab hbc)
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · have := inorderLt_asymm hab; rw [hba] at this; cases this
  le_total a b := by
    rcases inorderLt_trichotomy a.bits b.bits with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (InorderTree.ext h))
    · exact Or.inr (Or.inr h)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | hba)
      · rw [inorderLt_irrefl] at h; cases h
      · rw [inorderLt_asymm h] at hba; cases hba
    · rintro ⟨rfl | hab, hnot⟩
      · exact (hnot (Or.inl rfl)).elim
      · exact hab
  toDecidableLE a b := by
    change Decidable (a = b ∨ inorderLt a.bits b.bits = true)
    infer_instance

/-- Order-preserving map from `ℚ` into binary tree addresses ordered by `inorderLt`. -/
private theorem exists_rat_to_inorderTree :
    ∃ f : ℚ → List Bool, ∀ p q : ℚ, p < q → inorderLt (f p) (f q) = true := by
  have _ : Countable InorderTree :=
    Function.Injective.countable (f := InorderTree.bits) fun _ _ h ↦ InorderTree.ext h
  have _ : DenselyOrdered InorderTree :=
    ⟨fun a b h ↦ by
      obtain ⟨w, hw1, hw2⟩ := inorderLt_dense h
      exact ⟨⟨w⟩, hw1, hw2⟩⟩
  have _ : NoMinOrder InorderTree :=
    ⟨fun a ↦ ⟨⟨a.bits ++ [false]⟩, inorderLt_append_false a.bits⟩⟩
  have _ : NoMaxOrder InorderTree :=
    ⟨fun a ↦ ⟨⟨a.bits ++ [true]⟩, inorderLt_append_true a.bits⟩⟩
  have _ : Nonempty InorderTree := ⟨⟨[]⟩⟩
  obtain ⟨iso⟩ := Order.iso_of_countable_dense ℚ InorderTree
  exact ⟨fun q ↦ (iso q).bits, fun p q hpq ↦ iso.strictMono hpq⟩

/-- Finite binary tree of depth at most `N`. -/
@[ext]
private structure TreeFin (N : ℕ) where
  bits : List Bool
  len_le : bits.length ≤ N
  deriving DecidableEq

private theorem finite_treeFin (N : ℕ) : Finite (TreeFin N) := by
  let f : TreeFin N → Fin (N + 1) × (Fin N → Bool) :=
    fun w ↦ (⟨w.bits.length, Nat.lt_succ_of_le w.len_le⟩, fun i ↦ w.bits.getD i.1 false)
  have hf : Function.Injective f := by
    intro a b hab
    have hlen : a.bits.length = b.bits.length := congrArg (fun p ↦ p.1.1) hab
    refine TreeFin.ext (List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_)
    have hget := congrFun (congrArg Prod.snd hab) ⟨i, lt_of_lt_of_le hi₁ a.len_le⟩
    dsimp [f] at hget
    simpa [List.getD_eq_getElem?_getD, hi₁, hi₂] using hget
  exact Finite.of_injective f hf

private local instance instLinearOrderTreeFin (N : ℕ) : LinearOrder (TreeFin N) :=
  LinearOrder.lift' (fun t : TreeFin N ↦ (⟨t.bits⟩ : InorderTree))
    fun _ _ h ↦ TreeFin.ext (congrArg InorderTree.bits h)

/-- Strictly monotone inorder ranking of `TreeFin N` into `Fin K`. -/
private noncomputable def treeFinRank (N : ℕ) :
    { K : ℕ // ∃ rank : TreeFin N → Fin K,
      ∀ t u : TreeFin N, inorderLt t.bits u.bits = true → rank t < rank u } := by
  let _ : Finite (TreeFin N) := finite_treeFin N
  let _ : Fintype (TreeFin N) := Fintype.ofFinite (TreeFin N)
  let iso : TreeFin N ≃o Fin (Fintype.card (TreeFin N)) :=
    (Fintype.orderIsoFinOfCardEq (α := TreeFin N) rfl).symm
  exact ⟨Fintype.card (TreeFin N), iso, fun t u h ↦ iso.strictMono (show t < u from h)⟩

end InorderTreeOrder

/-! ### Finite-domain forcing via countable closed target -/

section FiniteDomainForcing

private theorem finSat_of_strictMono_tree_into_countable_closed {V : GoedelSet} {M : Type}
    [Nonempty M] (I : GInterp stdLang V M) (φ : Cslib.Logic.FO.RawFormula)
    (hb : BaseModel I)
    (hcong : ∀ (r k : ℕ), (r, k) ∈ φ.atoms → ∀ (as bs : Fin k → M),
      (∀ i : Fin k, DomP I (as i) ∧ DomP I (bs i) ∧ EqP I (as i) (bs i)) →
      0 < I.relMap (n := k) (r + 10) as → 0 < I.relMap (n := k) (r + 10) bs)
    (hφ_sat : I.eval Empty.elim Fin.elim0
      (toGFormula (closeEx φ.varBound (transRaw φ.varBound 0 φ)) 0
        (le_of_eq (varBound_closeEx φ.varBound _
          (by simpa using varBound_transRaw φ 0 le_rfl)))) = 1)
    {K : Set ℝ} (hK_closed : IsClosed K) (hK_sub : K ⊆ Set.Icc (0 : ℝ) 1)
    (hK_count : K.Countable)
    (val : { t : M // TreeP I t } → ℝ)
    (hval_mem : ∀ t, val t ∈ K)
    (hval_mono : ∀ t u, LtTP I t.1 u.1 → val t < val u) :
    φ.FinSat := by
  classical
  let DomSub := { x : M // DomP I x }
  let TreeSub := { t : M // TreeP I t }
  let instSetoid : Setoid DomSub :=
    { r := fun a b ↦ EqP I a.1 b.1
      iseqv := ⟨fun a ↦ hb.eq_refl a.1 a.2, fun {a b} h ↦ hb.eq_symm a.1 b.1 a.2 b.2 h,
        fun {a b c} h1 h2 ↦ hb.eq_trans a.1 b.1 c.1 a.2 b.2 c.2 h1 h2⟩ }
  let D := Quotient instSetoid
  let q : DomSub → D := Quotient.mk instSetoid
  have hq_surj : Function.Surjective q := Quotient.exists_rep
  have hq_eq : ∀ a b : DomSub, q a = q b ↔ EqP I a.1 b.1 :=
    fun _ _ ↦ Quotient.eq (r := instSetoid)
  obtain ⟨root, hroot_tree, x₀, hx₀_dom, hx₀_zero, hroot_lvl⟩ := hb.tree_root
  have hD_nonempty : Nonempty D := ⟨q ⟨x₀, hx₀_dom⟩⟩
  -- Step 1: Prove `Finite D` by ruling out an infinite `Succ`-chain from `x₀`.
  let Reachable (x : DomSub) : Prop :=
    ∃ (n : ℕ) (c : Fin (n + 1) → DomSub),
      c 0 = ⟨x₀, hx₀_dom⟩ ∧ c (Fin.last n) = x ∧
      ∀ i : Fin n, SuccP I (c i.castSucc).1 (c i.succ).1
  have hD_fin : Finite D := by
    by_cases hterm : ∃ x : DomSub, Reachable x ∧ ∀ y : DomSub, ¬LtP I x.1 y.1
    · rcases hterm with ⟨x_max, ⟨n, c, hc0, hcn, hc_succ⟩, hmax⟩
      have hsurj : Function.Surjective fun i : Fin (n + 1) ↦ q (c i) := by
        intro d
        obtain ⟨w, rfl⟩ := hq_surj d
        by_contra hnot
        push Not at hnot
        have hlt_all : ∀ (k : ℕ) (hk : k ≤ n), LtP I (c ⟨k, by omega⟩).1 w.1 := by
          intro k
          induction k with
          | zero =>
            intro hk
            have hne : ¬EqP I w.1 (c ⟨0, by omega⟩).1 := fun heq ↦
              hnot 0 ((hq_eq _ _).mpr (hb.eq_symm _ _ w.2 (c 0).2 heq))
            have hnotlt : ¬LtP I w.1 (c ⟨0, by omega⟩).1 := by
              have h0eq : c ⟨0, by omega⟩ = ⟨x₀, hx₀_dom⟩ := hc0
              rw [h0eq]; exact hb.zero_min x₀ w.1 hx₀_dom hx₀_zero w.2
            rcases hb.lt_trich (c ⟨0, by omega⟩).1 w.1 (c ⟨0, by omega⟩).2 w.2 with
              h | h | h
            · exact h
            · exact (hne (hb.eq_symm _ _ (c ⟨0, by omega⟩).2 w.2 h)).elim
            · exact (hnotlt h).elim
          | succ k ih =>
            intro hk
            have hprev := ih (by omega)
            have hsucc : SuccP I (c ⟨k, by omega⟩).1 (c ⟨k + 1, by omega⟩).1 :=
              hc_succ ⟨k, by omega⟩
            obtain ⟨_, hno_btwn⟩ := hb.succ_imm _ _ (c ⟨k, by omega⟩).2
              (c ⟨k + 1, by omega⟩).2 hsucc
            have hne : ¬EqP I (c ⟨k + 1, by omega⟩).1 w.1 := fun heq ↦
              hnot ⟨k + 1, by omega⟩ ((hq_eq _ _).mpr heq)
            rcases hb.lt_trich (c ⟨k + 1, by omega⟩).1 w.1 (c ⟨k + 1, by omega⟩).2 w.2 with
              h | h | h
            · exact h
            · exact (hne h).elim
            · exact (hno_btwn w.1 w.2 ⟨hprev, h⟩).elim
        have hlt_max := hlt_all n le_rfl
        have hlast : c ⟨n, by omega⟩ = x_max := hcn
        rw [hlast] at hlt_max
        exact hmax w hlt_max
      exact Finite.of_surjective _ hsurj
    · exfalso
      push Not at hterm
      have hnext : ∀ x : { x : DomSub // Reachable x },
          ∃ y : { y : DomSub // Reachable y }, SuccP I x.1.1 y.1.1 := by
        rintro ⟨x, ⟨n, c, hc0, hcn, hc_succ⟩⟩
        obtain ⟨y₀, hy₀⟩ := hterm x ⟨n, c, hc0, hcn, hc_succ⟩
        obtain ⟨y, hy_dom, hy_succ⟩ := hb.succ_ex x.1 x.2 ⟨y₀.1, y₀.2, hy₀⟩
        refine ⟨⟨⟨y, hy_dom⟩, n + 1, Fin.snoc c ⟨y, hy_dom⟩, ?_, ?_, ?_⟩, hy_succ⟩
        · simpa [Fin.snoc_castSucc] using hc0
        · exact Fin.snoc_last (α := fun _ ↦ DomSub) ⟨y, hy_dom⟩ c
        · intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hcn]
            exact hy_succ
          · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
            exact hc_succ j
      let seqR : ℕ → { x : DomSub // Reachable x } :=
        Nat.rec ⟨⟨x₀, hx₀_dom⟩, 0, fun _ ↦ ⟨x₀, hx₀_dom⟩, rfl, rfl, fun i ↦ Fin.elim0 i⟩
          fun _ cur ↦ Classical.choose (hnext cur)
      have hseq_succ : ∀ n : ℕ, SuccP I (seqR n).1.1 (seqR (n + 1)).1.1 := fun n ↦
        Classical.choose_spec (hnext (seqR n))
      let splitAux (n : ℕ) (t : TreeSub) (hlvl : LevelP I t.1 (seqR n).1.1) :
          { p : TreeSub × TreeSub //
            LevelP I p.1.1 (seqR (n + 1)).1.1 ∧ LevelP I p.2.1 (seqR (n + 1)).1.1 ∧
            DescP I t.1 p.1.1 ∧ DescP I t.1 p.2.1 ∧
            (∀ u : TreeSub, DescP I p.1.1 u.1 → LtTP I u.1 t.1) ∧
            (∀ u : TreeSub, DescP I p.2.1 u.1 → LtTP I t.1 u.1) } :=
        let h := hb.tree_split t.1 (seqR n).1.1 (seqR (n + 1)).1.1 t.2 (seqR n).1.2
          (seqR (n + 1)).1.2 hlvl (hseq_succ n)
        let l : M := Classical.choose h
        have hl := Classical.choose_spec h
        let r : M := Classical.choose hl.2
        have hr := Classical.choose_spec hl.2
        ⟨(⟨l, hl.1⟩, ⟨r, hr.1⟩), hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
          fun u hu ↦ hr.2.2.2.2.2.1 u.1 u.2 hu, fun u hu ↦ hr.2.2.2.2.2.2 u.1 u.2 hu⟩
      let nodeRev : (r : List Bool) → { t : TreeSub // LevelP I t.1 (seqR r.length).1.1 } :=
        fun r ↦ List.rec ⟨⟨root, hroot_tree⟩, hroot_lvl⟩
          (fun b r cur ↦
            let sp := splitAux r.length cur.1 cur.2
            if b then ⟨sp.1.2, sp.2.2.1⟩ else ⟨sp.1.1, sp.2.1⟩) r
      let node (w : List Bool) : TreeSub := (nodeRev w.reverse).1
      have hdesc_step_false : ∀ w : List Bool, DescP I (node w).1 (node (w ++ [false])).1 := by
        intro w
        have hrev : (w ++ [false]).reverse = false :: w.reverse := by simp
        dsimp only [node]; rw [hrev]
        exact (splitAux w.reverse.length (nodeRev w.reverse).1 (nodeRev w.reverse).2).2.2.2.1
      have hdesc_step_true : ∀ w : List Bool, DescP I (node w).1 (node (w ++ [true])).1 := by
        intro w
        have hrev : (w ++ [true]).reverse = true :: w.reverse := by simp
        dsimp only [node]; rw [hrev]
        exact (splitAux w.reverse.length (nodeRev w.reverse).1 (nodeRev w.reverse).2).2.2.2.2.1
      have hdesc_append : ∀ w u : List Bool, DescP I (node w).1 (node (w ++ u)).1 := by
        intro w u
        induction u using List.reverseRecOn with
        | nil => simp [hb.desc_refl (node w).1 (node w).2]
        | append_singleton u b ih =>
          rw [← List.append_assoc]
          cases b
          · exact hb.desc_trans _ _ _ (node w).2 (node (w ++ u)).2 (node (w ++ u ++ [false])).2 ih
              (hdesc_step_false (w ++ u))
          · exact hb.desc_trans _ _ _ (node w).2 (node (w ++ u)).2 (node (w ++ u ++ [true])).2 ih
              (hdesc_step_true (w ++ u))
      have hlt_false : ∀ w u : List Bool, LtTP I (node (w ++ false :: u)).1 (node w).1 := by
        intro w u
        have hrev : (w ++ [false]).reverse = false :: w.reverse := by simp
        have hsp :=
          (splitAux w.reverse.length (nodeRev w.reverse).1 (nodeRev w.reverse).2).2.2.2.2.2.1
        have hdesc : DescP I (node (w ++ [false])).1 (node (w ++ false :: u)).1 := by
          have heq : w ++ false :: u = (w ++ [false]) ++ u := by simp
          rw [heq]; exact hdesc_append (w ++ [false]) u
        dsimp only [node] at hdesc ⊢
        rw [hrev] at hdesc
        exact hsp (nodeRev (w ++ false :: u).reverse).1 hdesc
      have hlt_true : ∀ w u : List Bool, LtTP I (node w).1 (node (w ++ true :: u)).1 := by
        intro w u
        have hrev : (w ++ [true]).reverse = true :: w.reverse := by simp
        have hsp :=
          (splitAux w.reverse.length (nodeRev w.reverse).1 (nodeRev w.reverse).2).2.2.2.2.2.2
        have hdesc : DescP I (node (w ++ [true])).1 (node (w ++ true :: u)).1 := by
          have heq : w ++ true :: u = (w ++ [true]) ++ u := by simp
          rw [heq]; exact hdesc_append (w ++ [true]) u
        dsimp only [node] at hdesc ⊢
        rw [hrev] at hdesc
        exact hsp (nodeRev (w ++ true :: u).reverse).1 hdesc
      have hnode_mono : ∀ {w₁ w₂ : List Bool},
          inorderLt w₁ w₂ = true → LtTP I (node w₁).1 (node w₂).1 := by
        intro w₁ w₂ hlt
        rcases inorderLt_cases hlt with ⟨p, ⟨rfl, v, rfl⟩ | ⟨⟨u, rfl⟩, rfl⟩ |
            ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩⟩
        · exact hlt_true w₁ v
        · exact hlt_false w₂ u
        · exact hb.ltT_trans _ _ _ (node _).2 (node p).2 (node _).2
            (hlt_false p u) (hlt_true p v)
      obtain ⟨ratTree, hrat⟩ := exists_rat_to_inorderTree
      let f : ℚ → ℝ := fun r ↦ val (node (ratTree r))
      have hf_mono : StrictMono f := fun a b hab ↦ hval_mono _ _ (hnode_mono (hrat a b hab))
      exact not_countable_of_isClosed_of_strictMono_rat hK_closed hK_sub f hf_mono
        (fun _ ↦ hval_mem _) hK_count
  -- Step 2: Transfer `hφ_sat` to classical satisfaction of `φ` on the finite domain `D`.
  let J : ℕ → List D → Prop := fun r ds ↦
    ∃ as : Fin ds.length → DomSub, (List.ofFn fun i ↦ q (as i)) = ds ∧
      0 < I.relMap (n := ds.length) (r + 10) (fun i ↦ (as i).1)
  have hJ_rel : ∀ (r k : ℕ), (r, k) ∈ φ.atoms → ∀ (as : Fin k → DomSub),
      J r (List.ofFn fun i ↦ q (as i)) ↔ 0 < I.relMap (n := k) (r + 10) (fun i ↦ (as i).1) := by
    intro r k hrk as
    constructor
    · rintro ⟨bs, hbs_eq, hbs_pos⟩
      have hlen : (List.ofFn fun i ↦ q (as i)).length = k := List.length_ofFn
      have hrc : ∀ (m : ℕ) (hm : m = k) (u : Fin m → DomSub),
          (List.ofFn fun i ↦ q (u i)) = List.ofFn (fun i ↦ q (as i)) →
          0 < I.relMap (n := m) (r + 10) (fun i ↦ (u i).1) →
          0 < I.relMap (n := k) (r + 10) (fun i ↦ (as i).1) := by
        intro m hm u hu hpos
        subst hm
        refine hcong r m hrk (fun i ↦ (u i).1) (fun i ↦ (as i).1) (fun i ↦ ?_) hpos
        have hget : (List.ofFn fun j ↦ q (u j))[i.1]'(by simp) =
            (List.ofFn fun j ↦ q (as j))[i.1]'(by simp) := by simp [hu]
        simp only [List.getElem_ofFn] at hget
        exact ⟨(u i).2, (as i).2, (hq_eq _ _).mp hget⟩
      exact hrc _ hlen bs hbs_eq hbs_pos
    · intro hpos
      have hlen : (List.ofFn fun i ↦ q (as i)).length = k := List.length_ofFn
      refine ⟨fun i ↦ as (i.cast hlen), ?_, ?_⟩
      · apply List.ext_getElem
        · simp
        · intro i hi₁ hi₂; simp
      · have hrc : ∀ (m : ℕ) (hm : m = k) (u : Fin m → M),
            (∀ i : Fin m, u i = (as (i.cast hm)).1) →
            I.relMap (n := m) (r + 10) u = I.relMap (n := k) (r + 10) (fun i ↦ (as i).1) := by
          intro m hm u hu; subst hm; congr 1; exact funext hu
        rw [hrc _ hlen _ (fun _ ↦ rfl)]
        exact hpos
  have hcl := eval_closeEx I φ.varBound (transRaw φ.varBound 0 φ)
    (by simpa using varBound_transRaw φ 0 le_rfl)
    (fun xs ↦ eval_transRaw_crisp I φ.varBound φ 0 le_rfl xs)
  rw [hcl] at hφ_sat
  split_ifs at hφ_sat with hex
  · obtain ⟨xs, hxs_dom, hxs_sat⟩ := hex
    let v : ℕ → D := fun y ↦ if hy : y < φ.varBound then q ⟨xs ⟨y, hy⟩, hxs_dom ⟨y, hy⟩⟩
      else q ⟨x₀, hx₀_dom⟩
    have hev := eval_transRaw I q hq_surj hq_eq J φ.varBound φ le_rfl hJ_rel 0
      (xs ∘ Fin.cast (Nat.add_zero _)) v (fun y hy ↦ ⟨hxs_dom ⟨y, hy⟩, by simp [v, hy]⟩)
    change I.eval Empty.elim (xs ∘ Fin.cast (Nat.add_zero _))
      (toGFormula (transRaw φ.varBound 0 φ) (φ.varBound + 0)
        (varBound_transRaw φ 0 le_rfl)) = 1 at hxs_sat
    rw [hev] at hxs_sat
    split_ifs at hxs_sat with hreal
    · exact ⟨D, hD_fin, hD_nonempty, J, v, hreal⟩
    · norm_num at hxs_sat
  · norm_num at hφ_sat

end FiniteDomainForcing

/-! ### Finite-model countermodel constructions and non-r.e. theorems -/

section Countermodels

/-- Parameter record for constructing finite-model countermodel interpretations. -/
private structure FinCounterData (V : GoedelSet) (N : ℕ) where
  J : ℕ → List (Fin (N + 1)) → Prop
  aVal : ℝ
  haVal : aVal ∈ V
  q1Val : TreeFin N → ℝ
  hq1 : ∀ t, q1Val t ∈ V
  tVal : ℕ → ℝ
  htVal : ∀ n, tVal n ∈ V
  q2Val : ℕ → TreeFin N → ℝ
  hq2 : ∀ n t, q2Val n t ∈ V

/-- Common finite-model Gödel interpretation on `Fin (N + 1) ⊕ TreeFin N ⊕ ℕ` parameterized by
`d : FinCounterData V N`. -/
private noncomputable def mkFinCounterInterp {V : GoedelSet} {N : ℕ} (d : FinCounterData V N) :
    GInterp stdLang V (Fin (N + 1) ⊕ TreeFin N ⊕ ℕ) := by
  classical
  refine
    { funMap := fun _ _ ↦ Sum.inl 0
      relMap := fun {n} R xs ↦
        if 10 ≤ R then
          if h : ∀ i : Fin n, (xs i).isLeft then
            if d.J (R - 10) (List.ofFn fun i ↦ (xs i).getLeft (h i)) then 1 else 0
          else 0
        else match n with
        | 0 => match R with | 0 => d.aVal | _ => 0
        | 1 => match R with
          | 0 => if (xs 0).isLeft then 1 else 0
          | 1 => if xs 0 = .inl 0 then 1 else 0
          | 2 => match xs 0 with | .inr (.inl _) => 1 | _ => 0
          | 3 => match xs 0 with | .inr (.inl t) => d.q1Val t | _ => 0
          | 4 => match xs 0 with | .inr (.inr _) => 1 | _ => 0
          | 5 => match xs 0 with | .inr (.inr m) => d.tVal m | _ => 0
          | _ => 0
        | 2 => match R with
          | 0 => match xs 0, xs 1 with | .inl x, .inl y => if x = y then 1 else 0 | _, _ => 0
          | 1 => match xs 0, xs 1 with | .inl x, .inl y => if x < y then 1 else 0 | _, _ => 0
          | 2 => match xs 0, xs 1 with
            | .inl x, .inl y => if x.1 + 1 = y.1 then 1 else 0
            | _, _ => 0
          | 3 => match xs 0, xs 1 with
            | .inr (.inl t), .inl x => if t.bits.length = x.1 then 1 else 0
            | _, _ => 0
          | 4 => match xs 0, xs 1 with
            | .inr (.inl t), .inr (.inl u) => if t.bits <+: u.bits then 1 else 0
            | _, _ => 0
          | 5 => match xs 0, xs 1 with
            | .inr (.inl t), .inr (.inl u) => if inorderLt t.bits u.bits = true then 1 else 0
            | _, _ => 0
          | 6 => match xs 0, xs 1 with | .inr (.inr m), .inr (.inl t) => d.q2Val m t | _, _ => 0
          | _ => 0
        | _ => 0
      relMap_mem := fun {n} R xs ↦ by
        have hite : ∀ (P : Prop) [Decidable P], (if P then (1 : ℝ) else 0) ∈ V := fun _ _ ↦ by
          split_ifs <;> first | exact V.one_mem | exact V.zero_mem
        split_ifs
        · exact V.one_mem
        · exact V.zero_mem
        · exact V.zero_mem
        · split
          · split
            · exact d.haVal
            · exact V.zero_mem
          · split
            · exact hite _
            · exact hite _
            · split <;> first | exact V.one_mem | exact V.zero_mem
            · split <;> first | exact d.hq1 _ | exact V.zero_mem
            · split <;> first | exact V.one_mem | exact V.zero_mem
            · split <;> first | exact d.htVal _ | exact V.zero_mem
            · exact V.zero_mem
          · split <;>
              first
              | exact V.zero_mem
              | (split <;> first | exact hite _ | exact d.hq2 _ _ | exact V.zero_mem)
          · exact V.zero_mem }

private theorem zero_lt_ite_one_zero (P : Prop) [Decidable P] :
    (0 : ℝ) < (if P then 1 else 0) ↔ P := by
  split_ifs with h <;> simp [h]

private theorem mkFinCounterInterp_relA {V : GoedelSet} {N : ℕ} (d : FinCounterData V N) :
    (mkFinCounterInterp d).relMap (n := 0) relA ![] = d.aVal := by
  change (mkFinCounterInterp d).relMap (n := 0) 0 ![] = d.aVal
  simp [mkFinCounterInterp]

private theorem mkFinCounterInterp_domP {V : GoedelSet} {N : ℕ} (d : FinCounterData V N)
    (x : Fin (N + 1) ⊕ TreeFin N ⊕ ℕ) :
    DomP (mkFinCounterInterp d) x ↔ ∃ a, x = .inl a := by
  change 0 < (mkFinCounterInterp d).relMap (n := 1) 0 ![x] ↔ _
  cases x <;> simp [mkFinCounterInterp]

private theorem mkFinCounterInterp_zeroP {V : GoedelSet} {N : ℕ} (d : FinCounterData V N)
    (x : Fin (N + 1)) :
    ZeroP (mkFinCounterInterp d) (.inl x) ↔ x = 0 := by
  change 0 < (mkFinCounterInterp d).relMap (n := 1) 1 ![.inl x] ↔ _
  simp [mkFinCounterInterp, zero_lt_ite_one_zero]

private theorem mkFinCounterInterp_treeP {V : GoedelSet} {N : ℕ} (d : FinCounterData V N)
    (t : Fin (N + 1) ⊕ TreeFin N ⊕ ℕ) :
    TreeP (mkFinCounterInterp d) t ↔ ∃ w, t = .inr (.inl w) := by
  change 0 < (mkFinCounterInterp d).relMap (n := 1) 2 ![t] ↔ _
  rcases t with _ | (w | _) <;> simp [mkFinCounterInterp]

private theorem mkFinCounterInterp_relQ1 {V : GoedelSet} {N : ℕ} (d : FinCounterData V N)
    (w : TreeFin N) :
    (mkFinCounterInterp d).relMap (n := 1) relQ1 ![.inr (.inl w)] = d.q1Val w := by
  change (mkFinCounterInterp d).relMap (n := 1) 3 ![.inr (.inl w)] = d.q1Val w
  simp [mkFinCounterInterp]

private theorem mkFinCounterInterp_thrP {V : GoedelSet} {N : ℕ} (d : FinCounterData V N)
    (z : Fin (N + 1) ⊕ TreeFin N ⊕ ℕ) :
    ThrP (mkFinCounterInterp d) z ↔ ∃ m, z = .inr (.inr m) := by
  change 0 < (mkFinCounterInterp d).relMap (n := 1) 4 ![z] ↔ _
  rcases z with _ | (_ | m) <;> simp [mkFinCounterInterp]

private theorem mkFinCounterInterp_relT {V : GoedelSet} {N : ℕ} (d : FinCounterData V N)
    (m : ℕ) :
    (mkFinCounterInterp d).relMap (n := 1) relT ![.inr (.inr m)] = d.tVal m := by
  change (mkFinCounterInterp d).relMap (n := 1) 5 ![.inr (.inr m)] = d.tVal m
  simp [mkFinCounterInterp]

private theorem mkFinCounterInterp_eqP {V : GoedelSet} {N : ℕ} (d : FinCounterData V N)
    (x y : Fin (N + 1)) :
    EqP (mkFinCounterInterp d) (.inl x) (.inl y) ↔ x = y := by
  change 0 < (mkFinCounterInterp d).relMap (n := 2) 0 ![.inl x, .inl y] ↔ _
  simp [mkFinCounterInterp, zero_lt_ite_one_zero]

private theorem mkFinCounterInterp_ltP {V : GoedelSet} {N : ℕ} (d : FinCounterData V N)
    (x y : Fin (N + 1)) :
    LtP (mkFinCounterInterp d) (.inl x) (.inl y) ↔ x < y := by
  change 0 < (mkFinCounterInterp d).relMap (n := 2) 1 ![.inl x, .inl y] ↔ _
  simp [mkFinCounterInterp, zero_lt_ite_one_zero]

private theorem mkFinCounterInterp_succP {V : GoedelSet} {N : ℕ} (d : FinCounterData V N)
    (x y : Fin (N + 1)) :
    SuccP (mkFinCounterInterp d) (.inl x) (.inl y) ↔ x.1 + 1 = y.1 := by
  change 0 < (mkFinCounterInterp d).relMap (n := 2) 2 ![.inl x, .inl y] ↔ _
  simp [mkFinCounterInterp, zero_lt_ite_one_zero]

private theorem mkFinCounterInterp_levelP {V : GoedelSet} {N : ℕ} (d : FinCounterData V N)
    (w : TreeFin N) (x : Fin (N + 1)) :
    LevelP (mkFinCounterInterp d) (.inr (.inl w)) (.inl x) ↔ w.bits.length = x.1 := by
  change 0 < (mkFinCounterInterp d).relMap (n := 2) 3 ![.inr (.inl w), .inl x] ↔ _
  simp [mkFinCounterInterp, zero_lt_ite_one_zero]

private theorem mkFinCounterInterp_descP {V : GoedelSet} {N : ℕ} (d : FinCounterData V N)
    (w u : TreeFin N) :
    DescP (mkFinCounterInterp d) (.inr (.inl w)) (.inr (.inl u)) ↔ w.bits <+: u.bits := by
  change 0 < (mkFinCounterInterp d).relMap (n := 2) 4 ![.inr (.inl w), .inr (.inl u)] ↔ _
  simp [mkFinCounterInterp, zero_lt_ite_one_zero]

private theorem mkFinCounterInterp_ltTP {V : GoedelSet} {N : ℕ} (d : FinCounterData V N)
    (w u : TreeFin N) :
    LtTP (mkFinCounterInterp d) (.inr (.inl w)) (.inr (.inl u)) ↔
      inorderLt w.bits u.bits = true := by
  change 0 < (mkFinCounterInterp d).relMap (n := 2) 5 ![.inr (.inl w), .inr (.inl u)] ↔ _
  simp [mkFinCounterInterp, zero_lt_ite_one_zero]

private theorem mkFinCounterInterp_relQ2 {V : GoedelSet} {N : ℕ} (d : FinCounterData V N)
    (m : ℕ) (w : TreeFin N) :
    (mkFinCounterInterp d).relMap (n := 2) relQ2 ![.inr (.inr m), .inr (.inl w)] = d.q2Val m w := by
  change (mkFinCounterInterp d).relMap (n := 2) 6 ![.inr (.inr m), .inr (.inl w)] = d.q2Val m w
  simp [mkFinCounterInterp]

private theorem mkFinCounterInterp_base_cong_sat {V : GoedelSet} {N : ℕ}
    (d : FinCounterData V N) (v : ℕ → Fin (N + 1))
    (φ : Cslib.Logic.FO.RawFormula) (hreal : φ.Realize d.J v) :
    let I := mkFinCounterInterp d
    BaseModel I ∧
    (∀ (r k : ℕ), (r, k) ∈ φ.atoms → ∀ (as bs : Fin k → Fin (N + 1) ⊕ TreeFin N ⊕ ℕ),
      (∀ i : Fin k, DomP I (as i) ∧ DomP I (bs i) ∧ EqP I (as i) (bs i)) →
      0 < I.relMap (n := k) (r + 10) as → 0 < I.relMap (n := k) (r + 10) bs) ∧
    I.eval Empty.elim Fin.elim0
      (toGFormula (closeEx φ.varBound (transRaw φ.varBound 0 φ)) 0
        (le_of_eq (varBound_closeEx φ.varBound _
          (by simpa using varBound_transRaw φ 0 le_rfl)))) = 1 := by
  classical
  intro I
  have hDom := mkFinCounterInterp_domP d
  have hTree := mkFinCounterInterp_treeP d
  have hZero := mkFinCounterInterp_zeroP d
  have hEq := mkFinCounterInterp_eqP d
  have hLt := mkFinCounterInterp_ltP d
  have hSucc := mkFinCounterInterp_succP d
  have hLevel := mkFinCounterInterp_levelP d
  have hDesc := mkFinCounterInterp_descP d
  have hLtT := mkFinCounterInterp_ltTP d
  have hbase : BaseModel I :=
    { eq_refl := fun x hx ↦ by obtain ⟨a, rfl⟩ := (hDom x).mp hx; exact (hEq a a).mpr rfl
      eq_symm := fun x y hx hy hxy ↦ by
        obtain ⟨a, rfl⟩ := (hDom x).mp hx; obtain ⟨b, rfl⟩ := (hDom y).mp hy
        exact (hEq b a).mpr ((hEq a b).mp hxy).symm
      eq_trans := fun x y z hx hy hz h1 h2 ↦ by
        obtain ⟨a, rfl⟩ := (hDom x).mp hx; obtain ⟨b, rfl⟩ := (hDom y).mp hy
        obtain ⟨c, rfl⟩ := (hDom z).mp hz
        exact (hEq a c).mpr (((hEq a b).mp h1).trans ((hEq b c).mp h2))
      lt_irrefl := fun x hx ↦ by
        obtain ⟨a, rfl⟩ := (hDom x).mp hx; rw [hLt]; exact lt_irrefl a
      lt_trans := fun x y z hx hy hz h1 h2 ↦ by
        obtain ⟨a, rfl⟩ := (hDom x).mp hx; obtain ⟨b, rfl⟩ := (hDom y).mp hy
        obtain ⟨c, rfl⟩ := (hDom z).mp hz
        exact (hLt a c).mpr (lt_trans ((hLt a b).mp h1) ((hLt b c).mp h2))
      lt_trich := fun x y hx hy ↦ by
        obtain ⟨a, rfl⟩ := (hDom x).mp hx; obtain ⟨b, rfl⟩ := (hDom y).mp hy
        rcases lt_trichotomy a b with h | rfl | h
        · exact Or.inl ((hLt a b).mpr h)
        · exact Or.inr (Or.inl ((hEq a a).mpr rfl))
        · exact Or.inr (Or.inr ((hLt b a).mpr h))
      lt_cong := fun x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ h1 h2 hlt ↦ by
        obtain ⟨a₁, rfl⟩ := (hDom x₁).mp hx₁; obtain ⟨a₂, rfl⟩ := (hDom x₂).mp hx₂
        obtain ⟨b₁, rfl⟩ := (hDom y₁).mp hy₁; obtain ⟨b₂, rfl⟩ := (hDom y₂).mp hy₂
        have ha := (hEq a₁ a₂).mp h1; have hb := (hEq b₁ b₂).mp h2
        subst ha; subst hb; exact hlt
      zero_min := fun z x hz hzz hx ↦ by
        obtain ⟨a, rfl⟩ := (hDom z).mp hz; obtain ⟨b, rfl⟩ := (hDom x).mp hx
        have ha : a = 0 := (hZero a).mp hzz; subst ha
        rw [hLt]; exact not_lt_of_ge (Fin.zero_le b)
      succ_imm := fun x y hx hy hxy ↦ by
        obtain ⟨a, rfl⟩ := (hDom x).mp hx; obtain ⟨b, rfl⟩ := (hDom y).mp hy
        have hab := (hSucc a b).mp hxy
        refine ⟨(hLt a b).mpr (Fin.lt_def.mpr (by omega)), fun z hz hbt ↦ ?_⟩
        obtain ⟨c, rfl⟩ := (hDom z).mp hz
        have h1 := Fin.lt_def.mp ((hLt a c).mp hbt.1)
        have h2 := Fin.lt_def.mp ((hLt c b).mp hbt.2)
        omega
      succ_ex := fun x hx hex ↦ by
        obtain ⟨a, rfl⟩ := (hDom x).mp hx
        obtain ⟨y, hy, hxy⟩ := hex
        obtain ⟨b, rfl⟩ := (hDom y).mp hy
        have hlt := Fin.lt_def.mp ((hLt a b).mp hxy)
        exact ⟨.inl ⟨a.1 + 1, by omega⟩, (hDom _).mpr ⟨_, rfl⟩, (hSucc _ _).mpr rfl⟩
      tree_root := ⟨.inr (.inl ⟨[], Nat.zero_le N⟩), (hTree _).mpr ⟨_, rfl⟩,
        .inl 0, (hDom _).mpr ⟨0, rfl⟩, (hZero 0).mpr rfl, (hLevel _ _).mpr rfl⟩
      desc_refl := fun t ht ↦ by
        obtain ⟨w, rfl⟩ := (hTree t).mp ht; exact (hDesc w w).mpr List.prefix_rfl
      desc_trans := fun t u v ht hu hv h1 h2 ↦ by
        obtain ⟨w₁, rfl⟩ := (hTree t).mp ht; obtain ⟨w₂, rfl⟩ := (hTree u).mp hu
        obtain ⟨w₃, rfl⟩ := (hTree v).mp hv
        exact (hDesc w₁ w₃).mpr (((hDesc w₁ w₂).mp h1).trans ((hDesc w₂ w₃).mp h2))
      ltT_irrefl := fun t ht ↦ by
        obtain ⟨w, rfl⟩ := (hTree t).mp ht
        rw [hLtT, inorderLt_irrefl]; decide
      ltT_trans := fun t u v ht hu hv h1 h2 ↦ by
        obtain ⟨w₁, rfl⟩ := (hTree t).mp ht; obtain ⟨w₂, rfl⟩ := (hTree u).mp hu
        obtain ⟨w₃, rfl⟩ := (hTree v).mp hv
        exact (hLtT w₁ w₃).mpr (inorderLt_trans ((hLtT w₁ w₂).mp h1) ((hLtT w₂ w₃).mp h2))
      tree_split := fun t x y ht hx hy htx hxy ↦ by
        obtain ⟨w, rfl⟩ := (hTree t).mp ht; obtain ⟨a, rfl⟩ := (hDom x).mp hx
        obtain ⟨b, rfl⟩ := (hDom y).mp hy
        have hwa := (hLevel w a).mp htx
        have hab := (hSucc a b).mp hxy
        have hlen : w.bits.length + 1 ≤ N := by omega
        let l : TreeFin N := ⟨w.bits ++ [false], by simpa using hlen⟩
        let r : TreeFin N := ⟨w.bits ++ [true], by simpa using hlen⟩
        refine ⟨.inr (.inl l), (hTree _).mpr ⟨l, rfl⟩, .inr (.inl r), (hTree _).mpr ⟨r, rfl⟩,
          (hLevel l b).mpr (by simp [l]; omega), (hLevel r b).mpr (by simp [r]; omega),
          (hDesc w l).mpr ⟨[false], rfl⟩, (hDesc w r).mpr ⟨[true], rfl⟩,
          fun u hu hlu ↦ ?_, fun u hu hru ↦ ?_⟩
        · obtain ⟨wu, rfl⟩ := (hTree u).mp hu
          exact (hLtT wu w).mpr (inorderLt_append_false_prefix ((hDesc l wu).mp hlu))
        · obtain ⟨wu, rfl⟩ := (hTree u).mp hu
          exact (hLtT w wu).mpr (inorderLt_append_true_prefix ((hDesc r wu).mp hru)) }
  refine ⟨hbase, fun r k _ as bs hab hpos ↦ ?_, ?_⟩
  · have hEq_all : as = bs := by
      funext i
      obtain ⟨h1, h2, h3⟩ := hab i
      obtain ⟨x, hx⟩ := (hDom (as i)).mp h1
      obtain ⟨y, hy⟩ := (hDom (bs i)).mp h2
      rw [hx, hy] at h3 ⊢
      exact congrArg Sum.inl ((hEq x y).mp h3)
    rwa [← hEq_all]
  · let DomSub := { x : Fin (N + 1) ⊕ TreeFin N ⊕ ℕ // DomP I x }
    let q : DomSub → Fin (N + 1) :=
      fun x ↦ x.1.getLeft (by obtain ⟨a, ha⟩ := (hDom x.1).mp x.2; simp [ha])
    have hq_inl : ∀ a : Fin (N + 1), q ⟨.inl a, (hDom _).mpr ⟨a, rfl⟩⟩ = a := fun _ ↦ rfl
    have hq_surj : Function.Surjective q := fun a ↦ ⟨⟨.inl a, (hDom _).mpr ⟨a, rfl⟩⟩, rfl⟩
    have hq_eq : ∀ a b : DomSub, q a = q b ↔ EqP I a.1 b.1 := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨a, rfl⟩ := (hDom x).mp hx; obtain ⟨b, rfl⟩ := (hDom y).mp hy
      exact (hEq a b).symm
    have hJ_rel : ∀ (r k : ℕ), (r, k) ∈ φ.atoms → ∀ (as : Fin k → DomSub),
        d.J r (List.ofFn fun i ↦ q (as i)) ↔
          0 < I.relMap (n := k) (r + 10) (fun i ↦ (as i).1) := by
      intro r k _ as
      have hleft : ∀ i : Fin k, (as i).1.isLeft = true := fun i ↦ by
        obtain ⟨a, ha⟩ := (hDom (as i).1).mp (as i).2; simp [ha]
      have hge10 : 10 ≤ r + 10 := by omega
      have hget : (fun i : Fin k ↦ (as i).1.getLeft (hleft i)) = fun i ↦ q (as i) := rfl
      simp only [I, mkFinCounterInterp, hge10, ↓reduceIte, hleft, implies_true, ↓reduceDIte, hget,
        Nat.add_sub_cancel, zero_lt_ite_one_zero]
    rw [eval_closeEx I φ.varBound _ _ (fun xs ↦ eval_transRaw_crisp I φ.varBound φ 0 le_rfl xs)]
    split_ifs with hex
    · rfl
    · exfalso; apply hex
      refine ⟨fun i ↦ .inl (v i.1), fun i ↦ (hDom _).mpr ⟨_, rfl⟩, ?_⟩
      have hev := eval_transRaw I q hq_surj hq_eq d.J φ.varBound φ le_rfl hJ_rel 0
        (fun i : Fin (φ.varBound + 0) ↦ .inl (v i.1)) v
        (fun y hy ↦ ⟨(hDom _).mpr ⟨_, rfl⟩, hq_inl _⟩)
      change I.eval Empty.elim (fun i : Fin (φ.varBound + 0) ↦ .inl (v i.1))
        (toGFormula (transRaw φ.varBound 0 φ) (φ.varBound + 0)
          (varBound_transRaw φ 0 le_rfl)) = 1
      rw [hev]
      simp [hreal]

/-- In a countable infinite Gödel set `V`, `redCountable φ` is valid iff `φ` is not finitely
satisfiable. -/
theorem valid_redCountable_iff {V : GoedelSet}
    (hcount : V.carrier.Countable) (hinf : V.carrier.Infinite) (φ : Cslib.Logic.FO.RawFormula) :
    Valid (L := stdLang) V (redCountable φ) ↔ ¬φ.FinSat := by
  constructor
  · intro hval hfs
    obtain ⟨N, J, v, hreal⟩ := (Cslib.Logic.FO.RawFormula.finSat_iff_exists_satOnFin φ).mp hfs
    obtain ⟨K, rank, hrank⟩ := treeFinRank N
    have hinf' : (V.carrier \ {1}).Infinite := hinf.sdiff (Set.finite_singleton 1)
    obtain ⟨s, hs_sub, hs_card⟩ := hinf'.exists_subset_card_eq (K + 1)
    let emb : Fin (K + 1) ↪o ℝ := s.orderEmbOfFin hs_card
    have hemb_mem : ∀ i : Fin (K + 1), emb i ∈ V :=
      fun i ↦ (hs_sub (s.orderEmbOfFin_mem hs_card i)).1
    have hemb_lt : ∀ i : Fin (K + 1), emb i < 1 := fun i ↦
      lt_of_le_of_ne (V.le_one (hemb_mem i)) (hs_sub (s.orderEmbOfFin_mem hs_card i)).2
    let d : FinCounterData V N :=
      { J := J
        aVal := emb (Fin.last K)
        haVal := hemb_mem _
        q1Val := fun t ↦ emb (rank t).castSucc
        hq1 := fun _ ↦ hemb_mem _
        tVal := fun _ ↦ 0
        htVal := fun _ ↦ V.zero_mem
        q2Val := fun _ _ ↦ 0
        hq2 := fun _ _ ↦ V.zero_mem }
    let I := mkFinCounterInterp d
    obtain ⟨hb, hcong, hsat⟩ := mkFinCounterInterp_base_cong_sat d v φ hreal
    have hTree := mkFinCounterInterp_treeP d
    have hLtT := mkFinCounterInterp_ltTP d
    have hQ1 := mkFinCounterInterp_relQ1 d
    have hA := mkFinCounterInterp_relA d
    have hlt1 : I.evalSentence (redCountable φ) < 1 :=
      evalSentence_redCountable_lt_one_of I φ hb hcong hsat
        (fun t u ht hu hlt ↦ by
          obtain ⟨wt, rfl⟩ := (hTree t).mp ht
          obtain ⟨wu, rfl⟩ := (hTree u).mp hu
          rw [hQ1 wt, hQ1 wu]
          exact emb.strictMono
            (Fin.castSucc_lt_castSucc_iff.mpr (hrank wt wu ((hLtT wt wu).mp hlt))))
        (fun t ht ↦ by
          obtain ⟨wt, rfl⟩ := (hTree t).mp ht
          rw [hQ1 wt, hA]
          exact emb.monotone (le_of_lt (Fin.castSucc_lt_last (rank wt))))
        (by rw [hA]; exact hemb_lt (Fin.last K))
    exact ne_of_lt hlt1 ((valid_iff V (redCountable φ)).mp hval (Fin (N + 1) ⊕ TreeFin N ⊕ ℕ) I)
  · intro hnotfs
    rw [valid_iff]
    intro M _ I
    by_contra hne
    have hlt1 : I.evalSentence (redCountable φ) < 1 :=
      lt_of_le_of_ne (by rw [GInterp.evalSentence_eq]; exact I.eval_le_one _ _ _) hne
    obtain ⟨hb, hcong, hsat, hmono⟩ := evalSentence_redCountable_lt_one_extract I φ hlt1
    exact hnotfs (finSat_of_strictMono_tree_into_countable_closed I φ hb hcong hsat
      V.isClosed V.subset_Icc hcount (fun t ↦ I.relMap (n := 1) relQ1 ![t.1])
      (fun _ ↦ I.relMap_mem _ _) (fun t u hlt ↦ hmono t.1 u.1 t.2 u.2 hlt))

/-- In a Gödel set `V` where `0` is not isolated yet admits a countable neighborhood in `V`,
`redNonIso φ` is valid iff `φ` is not finitely satisfiable. -/
theorem valid_redNonIso_iff {V : GoedelSet}
    (hnoniso : ¬IsIsolatedIn V 0)
    (hnbhd : ∃ U ∈ 𝓝 (0 : ℝ), (U ∩ V.carrier).Countable) (φ : Cslib.Logic.FO.RawFormula) :
    Valid (L := stdLang) V (redNonIso φ) ↔ ¬φ.FinSat := by
  constructor
  · intro hval hfs
    obtain ⟨N, J, v, hreal⟩ := (Cslib.Logic.FO.RawFormula.finSat_iff_exists_satOnFin φ).mp hfs
    obtain ⟨K, rank, hrank⟩ := treeFinRank N
    have hex_small : ∀ ε : ℝ, 0 < ε → ∃ x ∈ V, 0 < x ∧ x < ε := by
      intro ε hε
      by_contra hno
      push Not at hno
      exact hnoniso ((isIsolatedIn_zero_iff V).mpr ⟨ε, hε, hno⟩)
    let g0_ex := hex_small 1 zero_lt_one
    let gStep : ∀ _ : { y : ℝ // y ∈ V ∧ 0 < y }, ℕ → { y : ℝ // y ∈ V ∧ 0 < y } :=
      fun cur n ↦
        let h := hex_small (min cur.1 (1 / (n + 2 : ℝ)))
          (lt_min cur.2.2 (by positivity))
        ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
    let gSub : ℕ → { y : ℝ // y ∈ V ∧ 0 < y } :=
      Nat.rec ⟨Classical.choose g0_ex, (Classical.choose_spec g0_ex).1,
        (Classical.choose_spec g0_ex).2.1⟩ fun n cur ↦ gStep cur n
    let g : ℕ → ℝ := fun n ↦ (gSub n).1
    have hg_mem : ∀ n, g n ∈ V := fun n ↦ (gSub n).2.1
    have hg_lt1 : g 0 < 1 := (Classical.choose_spec g0_ex).2.2
    have hg_step_lt : ∀ n, g (n + 1) < g n := fun n ↦
      lt_of_lt_of_le (Classical.choose_spec (hex_small (min (gSub n).1 (1 / (n + 2 : ℝ)))
        (lt_min (gSub n).2.2 (by positivity)))).2.2 (min_le_left _ _)
    have hg_anti : StrictAnti g := strictAnti_nat_of_succ_lt hg_step_lt
    have hg_small : ∀ n, g (n + 1) < 1 / (n + 2 : ℝ) := fun n ↦
      lt_of_lt_of_le (Classical.choose_spec (hex_small (min (gSub n).1 (1 / (n + 2 : ℝ)))
        (lt_min (gSub n).2.2 (by positivity)))).2.2 (min_le_right _ _)
    let d : FinCounterData V N :=
      { J := J
        aVal := g 0
        haVal := hg_mem 0
        q1Val := fun _ ↦ 0
        hq1 := fun _ ↦ V.zero_mem
        tVal := g
        htVal := hg_mem
        q2Val := fun n t ↦ g (n + K - (rank t).1)
        hq2 := fun _ _ ↦ hg_mem _ }
    let I := mkFinCounterInterp d
    obtain ⟨hb, hcong, hsat⟩ := mkFinCounterInterp_base_cong_sat d v φ hreal
    have hTree := mkFinCounterInterp_treeP d
    have hThr := mkFinCounterInterp_thrP d
    have hLtT := mkFinCounterInterp_ltTP d
    have hT := mkFinCounterInterp_relT d
    have hQ2 := mkFinCounterInterp_relQ2 d
    have hA := mkFinCounterInterp_relA d
    have hlt1 : I.evalSentence (redNonIso φ) < 1 :=
      evalSentence_redNonIso_lt_one_of I φ hb hcong hsat
        (fun ε hε ↦ by
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          refine ⟨.inr (.inr (n + 1)), (hThr _).mpr ⟨n + 1, rfl⟩, ?_⟩
          rw [hT (n + 1)]
          have hle1 : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 / (n + 1 : ℝ) := by gcongr; linarith
          exact lt_trans (hg_small n) (lt_of_le_of_lt hle1 hn))
        (fun z t hz ht ↦ by
          obtain ⟨m, rfl⟩ := (hThr z).mp hz
          obtain ⟨wt, rfl⟩ := (hTree t).mp ht
          rw [hQ2 m wt, hT m]
          exact hg_anti (by have := (rank wt).2; omega))
        (fun z t u hz ht hu hlt ↦ by
          obtain ⟨m, rfl⟩ := (hThr z).mp hz
          obtain ⟨wt, rfl⟩ := (hTree t).mp ht
          obtain ⟨wu, rfl⟩ := (hTree u).mp hu
          rw [hQ2 m wt, hQ2 m wu]
          have hrl : (rank wt).1 < (rank wu).1 := hrank wt wu ((hLtT wt wu).mp hlt)
          exact hg_anti (by have := (rank wt).2; have := (rank wu).2; omega))
        (fun z t hz ht ↦ by
          obtain ⟨m, rfl⟩ := (hThr z).mp hz
          obtain ⟨wt, rfl⟩ := (hTree t).mp ht
          rw [hQ2 m wt, hA]
          exact le_of_lt (hg_anti (show (0 : ℕ) < m + K - (rank wt).1 by
            have := (rank wt).2; omega)))
        (by rw [hA]; exact hg_lt1)
    exact ne_of_lt hlt1 ((valid_iff V (redNonIso φ)).mp hval (Fin (N + 1) ⊕ TreeFin N ⊕ ℕ) I)
  · intro hnotfs
    obtain ⟨U, hU_nhds, hU_count⟩ := hnbhd
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := by positivity
    let K : Set ℝ := V.carrier ∩ Set.Iic δ
    have hK_closed : IsClosed K := V.isClosed.inter isClosed_Iic
    have hK_sub : K ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ V.subset_Icc hx.1
    have hK_sub_UV : K ⊆ U ∩ V.carrier := fun x hx ↦
      ⟨hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (V.nonneg hx.1)]
        have hx2 : x ≤ ε / 2 := hx.2
        linarith), hx.1⟩
    have hK_count : K.Countable := hU_count.mono hK_sub_UV
    rw [valid_iff]
    intro M _ I
    by_contra hne
    have hlt1 : I.evalSentence (redNonIso φ) < 1 :=
      lt_of_le_of_ne (by rw [GInterp.evalSentence_eq]; exact I.eval_le_one _ _ _) hne
    obtain ⟨hb, hcong, hsat, z₀, _, hleδ, hmono⟩ :=
      evalSentence_redNonIso_lt_one_extract I φ hlt1 hδ
    exact hnotfs (finSat_of_strictMono_tree_into_countable_closed I φ hb hcong hsat
      hK_closed hK_sub hK_count (fun t ↦ I.relMap (n := 2) relQ2 ![z₀, t.1])
      (fun t ↦ ⟨I.relMap_mem _ _, hleδ t.1 t.2⟩) (fun t u hlt ↦ hmono t.1 u.1 t.2 u.2 hlt))

/-- Validity in `G_V` is not recursively enumerable when `V` is countable and infinite. -/
theorem not_rePred_valid_of_countable_infinite {V : GoedelSet}
    (hcount : V.carrier.Countable) (hinf : V.carrier.Infinite) :
    ¬REPred (Valid (L := stdLang) V) := fun hre ↦
  Cslib.Logic.FO.RawFormula.not_rePred_not_finSat <|
    (hre.comp primrec_redCountable.to_comp).of_eq (valid_redCountable_iff hcount hinf)

/-- Validity in `G_V` is not recursively enumerable when `0` is not isolated in `V` and admits a
countable neighborhood in `V`. -/
theorem not_rePred_valid_of_countable_nhds_zero {V : GoedelSet}
    (hnoniso : ¬IsIsolatedIn V 0)
    (hnbhd : ∃ U ∈ 𝓝 (0 : ℝ), (U ∩ V.carrier).Countable) :
    ¬REPred (Valid (L := stdLang) V) := fun hre ↦
  Cslib.Logic.FO.RawFormula.not_rePred_not_finSat <|
    (hre.comp primrec_redNonIso.to_comp).of_eq (valid_redNonIso_iff hnoniso hnbhd)

/-- **Baaz–Preining–Zach Characterization Theorem** (`main.tex:663-669`, Theorem 1):
First-order validity in the Gödel logic `G_V` (over the standard first-order language `stdLang`)
is recursively enumerable if and only if:
1. `V` is finite, or
2. `V` is uncountable and `0` is isolated in `V`, or
3. `V` is uncountable and every neighborhood of `0` in `V` is uncountable (equivalently `0` lies
   in a perfect subset of `V`, see `uncountable_nhds_zero_iff_exists_perfect`). -/
theorem rePred_valid_iff (V : GoedelSet) :
    REPred (Valid (L := stdLang) V) ↔
      V.carrier.Finite ∨
      (¬V.carrier.Countable ∧ IsIsolatedIn V 0) ∨
      (¬V.carrier.Countable ∧ ∀ U ∈ 𝓝 (0 : ℝ), ¬(U ∩ V.carrier).Countable) := by
  constructor
  · intro hre
    by_cases hfin : V.carrier.Finite
    · exact Or.inl hfin
    · by_cases hcount : V.carrier.Countable
      · exact (not_rePred_valid_of_countable_infinite hcount hfin hre).elim
      · by_cases hiso : IsIsolatedIn V 0
        · exact Or.inr (Or.inl ⟨hcount, hiso⟩)
        · by_cases hall : ∀ U ∈ 𝓝 (0 : ℝ), ¬(U ∩ V.carrier).Countable
          · exact Or.inr (Or.inr ⟨hcount, hall⟩)
          · push Not at hall
            exact (not_rePred_valid_of_countable_nhds_zero hiso hall hre).elim
  · rintro (hfin | ⟨hunc, hiso⟩ | ⟨_, hall⟩)
    · exact rePred_valid_of_finite hfin
    · exact rePred_valid_of_uncountable_zero_isolated hunc hiso
    · exact rePred_valid_of_uncountable_nhds_zero hall

end Countermodels

end Papers.arxiv_2512_05772

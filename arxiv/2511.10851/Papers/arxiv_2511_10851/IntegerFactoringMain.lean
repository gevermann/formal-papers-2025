module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10851.IntegerFactoring

/-!
# Deterministic Integer Factoring from the Strong Prefactored Divisor Conjecture

This module formalizes Section 5.2–5.3 (`distinct_degree_factor.tex` lines 495–530, Theorem 5.5)
for arXiv:2511.10851, combining mixed-radix GAP indexing (`gapIndexProg`), GAP preprocessing,
BSGS interval products (`gapIntIntervalProg`), difference factoring (`factorDiffProg`), and
recursive interval splitting (`intFactorMainProg`) into
`integer_factoring_of_strongPrefactoredDivisorConjecture` and
`integer_factoring_of_strongPrefactoredDivisorConjecture_rpow`, proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_10851

open PaperLib Papers.arxiv_2511_10851.Computability

/-! ## Arithmetic, Bit-Length, and Generalized Arithmetic Progression Helpers -/

private theorem getElem_congr_idx {α : Type*} {xs : List α} {i₁ i₂ : ℕ} (h : i₁ = i₂)
    (h₁ : i₁ < xs.length) (h₂ : i₂ < xs.length) : xs[i₁]'h₁ = xs[i₂]'h₂ := by subst h; rfl

private theorem getElem_fn_congr {α β : Type*} (f : α → List β) {a b : α} {i j : ℕ}
    (hab : a = b) (hij : i = j) (hi : i < (f a).length) (hj : j < (f b).length) :
    (f a)[i]'hi = (f b)[j]'hj := by subst hab hij; rfl

private theorem bitLen_add_le (a b : ℕ) : bitLen (a + b) ≤ bitLen a + bitLen b := by
  have h1 := bitLen_mono (by omega : a + b ≤ 2 * max a b)
  by_cases h0 : max a b = 0
  · rw [show a = 0 by omega, show b = 0 by omega, Nat.add_zero, bitLen_zero]; omega
  · have hlt : 2 * max a b < 2 ^ (Nat.log 2 (max a b) + 2) := by
      have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (max a b)
      have : 2 ^ (Nat.log 2 (max a b) + 2) = 2 * 2 ^ (Nat.log 2 (max a b) + 1) := by ring
      omega
    have hlog := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).2 hlt
    have hbl : bitLen (2 * max a b) ≤ bitLen (max a b) + 1 := by rw [bitLen_def, bitLen_def]; omega
    have hmax : bitLen (max a b) = max (bitLen a) (bitLen b) := by
      rcases le_total a b with h | h
      · rw [max_eq_right h, max_eq_right (bitLen_mono h)]
      · rw [max_eq_left h, max_eq_left (bitLen_mono h)]
    have := bitLen_pos a; have := bitLen_pos b; omega

private theorem bitLen_mul_le (a b : ℕ) : bitLen (a * b) ≤ bitLen a + bitLen b := by
  by_cases ha : a = 0
  · subst ha; have := bitLen_pos b; rw [Nat.zero_mul, bitLen_zero]; omega
  · by_cases hb : b = 0
    · subst hb; have := bitLen_pos a; rw [Nat.mul_zero, bitLen_zero]; omega
    · have hlt : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) :=
        (Nat.mul_lt_mul'' (Nat.lt_pow_succ_log_self (by omega : 1 < 2) a)
          (Nat.lt_pow_succ_log_self (by omega : 1 < 2) b)).trans_eq
          (by rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, ← pow_add]; ring_nf)
      have hlog := (Nat.log_lt_iff_lt_pow (by omega)
        (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)).ne').2 hlt
      rw [bitLen_def, bitLen_def, bitLen_def]; omega

private theorem fastIntOpCost_ge_one (a b : ℕ) : 1 ≤ fastIntOpCost a b := by
  rw [fastIntOpCost_def]
  have h1 : 1 ≤ max (bitLen a) (bitLen b) := le_trans (bitLen_pos a) (le_max_left _ _)
  have h2 := bitLen_pos (max (bitLen a) (bitLen b)); nlinarith

private theorem bitLen_le_fastIntOpCost {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) :
    max (bitLen a) (bitLen b) ≤ fastIntOpCost M M := by
  have hsq : 1 ≤ bitLen (bitLen M) ^ 2 := by have := bitLen_pos (bitLen M); nlinarith
  rw [fastIntOpCost_def, max_self]
  exact le_trans (max_le (bitLen_mono ha) (bitLen_mono hb)) (Nat.le_mul_of_pos_right _ hsq)

private theorem exp_one_lt : Real.exp 1 < 11 / 4 := by
  have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by omega)
  have hs : (∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / (m.factorial : ℝ)) = 8 / 3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
  rw [hs] at hb; have := (abs_le.1 hb).2; norm_num at this ⊢; linarith

private theorem one_le_log_add_two {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Real.log ((n : ℝ) + 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) (by linarith [exp_one_lt])

private theorem rpow_two_mul {n : ℕ} (hn : 1 ≤ n) (β : ℝ) :
    (n : ℝ) ^ β * (n : ℝ) ^ β = (n : ℝ) ^ (2 * β) := by
  rw [← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ))]; ring_nf

private theorem arithProg_toList_length (p : Nat.ArithProg) : p.toList.length = p.bound + 1 := by
  rw [Nat.ArithProg.toList_eq_map_range, List.length_map, List.length_range]

private theorem arithProg_toList_getElem (p : Nat.ArithProg) {j : ℕ} (hj : j < p.bound + 1) :
    p.toList[j]'(by rw [arithProg_toList_length]; exact hj) = p.start + j * p.step := by
  simp only [Nat.ArithProg.toList_eq_map_range, List.getElem_map, List.getElem_range]

private theorem prodSize_pos (cs : List Nat.ArithProg) :
    0 < (Nat.GeneralizedAP.mk cs).prodSize := by
  rw [Nat.GeneralizedAP.prodSize_eq_prod]
  exact List.prod_pos fun _ hx => by rcases List.mem_map.1 hx with ⟨p, _, rfl⟩; omega

private theorem listSum_length (cs : List Nat.ArithProg) :
    (Nat.GeneralizedAP.listSum cs).length = (Nat.GeneralizedAP.mk cs).prodSize := by
  induction cs with
  | nil => rw [Nat.GeneralizedAP.listSum_nil, List.length_singleton, Nat.GeneralizedAP.prodSize_nil]
  | cons p cs ih =>
      rw [Nat.GeneralizedAP.listSum_cons, List.length_flatMap]
      have hmap : List.map (fun x => (List.map (fun y => x + y)
          (Nat.GeneralizedAP.listSum cs)).length) p.toList =
          List.replicate p.toList.length (Nat.GeneralizedAP.mk cs).prodSize := by
        apply List.ext_getElem <;> simp only [List.length_map, List.length_replicate]
        intro i _ _; simp only [List.getElem_map, List.getElem_replicate]; exact ih
      rw [hmap, List.sum_replicate, smul_eq_mul, arithProg_toList_length,
        Nat.GeneralizedAP.prodSize_cons]

private theorem gap_toList_length (g : Nat.GeneralizedAP) : g.toList.length = g.prodSize := by
  rw [Nat.GeneralizedAP.toList_eq_listSum]; exact listSum_length g.components

private theorem gap_toList_getElem (g : Nat.GeneralizedAP) {j : ℕ} (hj : j < g.prodSize) :
    g.toList[j]'(by rw [gap_toList_length]; exact hj) =
      (Nat.GeneralizedAP.listSum g.components)[j]'(by rw [listSum_length]; exact hj) := by
  simp only [Nat.GeneralizedAP.toList_eq_listSum]

private theorem arithProg_bound_le_prodSize {g : Nat.GeneralizedAP} {p : Nat.ArithProg}
    (hp : p ∈ g.components) : p.bound + 1 ≤ g.prodSize := by
  rcases g with ⟨cs⟩
  induction cs with
  | nil => cases hp
  | cons q cs ih =>
      rw [Nat.GeneralizedAP.prodSize_cons]
      rcases List.mem_cons.1 hp with rfl | hm
      · exact Nat.le_mul_of_pos_right _ (prodSize_pos cs)
      · exact le_trans (ih hm) (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ q.bound + 1))

private theorem flatMap_const_len_length {α β : Type*} (xs : List α) (f : α → List β) (P : ℕ)
    (hLen : ∀ x ∈ xs, (f x).length = P) : (xs.flatMap f).length = xs.length * P := by
  induction xs with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, hLen x List.mem_cons_self,
        ih (fun y hy => hLen y (List.mem_cons_of_mem x hy)), List.length_cons, Nat.succ_mul]; ring

private theorem flatMap_const_len_getElem {α β : Type*} (xs : List α) (f : α → List β)
    (P : ℕ) (hP : 0 < P) (hLen : ∀ x ∈ xs, (f x).length = P) {j : ℕ}
    (hj : j < xs.length * P) :
    (xs.flatMap f)[j]'(by rw [flatMap_const_len_length xs f P hLen]; exact hj) =
      (f (xs[j / P]'(Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))))[j % P]'(by
        rw [hLen _ (List.getElem_mem _)]; exact Nat.mod_lt j hP) := by
  induction xs generalizing j with
  | nil => simp only [List.length_nil, Nat.zero_mul] at hj; omega
  | cons x xs ih =>
      have hxLen := hLen x List.mem_cons_self
      have hLen' : ∀ y ∈ xs, (f y).length = P := fun y hy => hLen y (List.mem_cons_of_mem x hy)
      have hfmEq : (List.flatMap f (x :: xs))[j]'(by
            rw [flatMap_const_len_length _ f P hLen]; exact hj) =
          (f x ++ xs.flatMap f)[j]'(by
            rw [List.length_append, hxLen, flatMap_const_len_length xs f P hLen']
            rw [List.length_cons, Nat.succ_mul] at hj; omega) := by simp only [List.flatMap_cons]
      by_cases hlt : j < P
      · rw [hfmEq, List.getElem_append_left (by omega)]
        exact getElem_fn_congr f (by simp only [Nat.div_eq_of_lt hlt, List.getElem_cons_zero])
          (Nat.mod_eq_of_lt hlt).symm _ _
      · have hj' : j - P < xs.length * P := by rw [List.length_cons, Nat.succ_mul] at hj; omega
        have hP' : j = (j - P) + P := (Nat.sub_add_cancel (by omega : P ≤ j)).symm
        have hdiv : j / P = (j - P) / P + 1 := by conv_lhs => rw [hP', Nat.add_div_right _ hP]
        have hmod : j % P = (j - P) % P := by conv_lhs => rw [hP', Nat.add_mod_right]
        rw [hfmEq, List.getElem_append_right (by omega),
          getElem_congr_idx (by rw [hxLen] : j - (f x).length = j - P) _
            (by rw [flatMap_const_len_length xs f P hLen']; exact hj'), ih hLen' hj']
        exact getElem_fn_congr f (by simp only [hdiv, List.getElem_cons_succ]) hmod.symm _ _

/-- Structural mixed-radix indexing identity for `Nat.GeneralizedAP.listSum`. -/
public theorem gap_listSum_cons_getElem (p : Nat.ArithProg) (cs : List Nat.ArithProg) {j : ℕ}
    (hj : j < (Nat.GeneralizedAP.mk (p :: cs)).prodSize) :
    (Nat.GeneralizedAP.listSum (p :: cs))[j]'(by rw [listSum_length]; exact hj) =
      (p.start + (j / (Nat.GeneralizedAP.mk cs).prodSize) * p.step) +
        (Nat.GeneralizedAP.listSum cs)[j % (Nat.GeneralizedAP.mk cs).prodSize]'(by
          rw [listSum_length]; exact Nat.mod_lt j (prodSize_pos cs)) := by
  let P := (Nat.GeneralizedAP.mk cs).prodSize; have hP := prodSize_pos cs
  have hj' : j < p.toList.length * P := by
    dsimp only [P]; rw [arithProg_toList_length, ← Nat.GeneralizedAP.prodSize_cons]; exact hj
  have hfm := flatMap_const_len_getElem p.toList
    (fun a => List.map (fun b => a + b) (Nat.GeneralizedAP.listSum cs)) P hP
    (fun _ _ => by rw [List.length_map, listSum_length]) hj'
  have hdiv : j / P < p.bound + 1 := by
    rw [← arithProg_toList_length p]
    exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hj' (Nat.mul_comm _ _))
  simp only [Nat.GeneralizedAP.listSum_cons]
  rw [hfm, List.getElem_map, arithProg_toList_getElem p hdiv]

/-! ## Mixed-Radix Generalized Arithmetic Progression Indexing (`gapIndexProg`) -/

private def gapIndexStep (st : ℕ × ℕ) (p : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  (st.1 / (p.2.2 + 1), st.2 + (p.1 + (st.1 % (p.2.2 + 1)) * p.2.1))

private def gapIndexAPStep (st : ℕ × ℕ) (p : Nat.ArithProg) : ℕ × ℕ :=
  (st.1 / (p.bound + 1), st.2 + (p.start + (st.1 % (p.bound + 1)) * p.step))

private theorem gapIndexFoldl_eq_foldr (cs : List Nat.ArithProg) (st : ℕ × ℕ) :
    List.foldl gapIndexStep st (encodeGAP (Nat.GeneralizedAP.mk cs)).reverse =
      List.foldr (fun p acc => gapIndexAPStep acc p) st cs := by
  induction cs generalizing st with
  | nil => rfl
  | cons p cs ih =>
      rw [encodeGAP_def]
      simp only [List.map_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.foldr_cons]
      rw [← encodeGAP_def ⟨cs⟩, ih st]; rfl

private theorem gapIndexFoldr_eq (cs : List Nat.ArithProg) (j acc : ℕ) :
    List.foldr (fun p st => gapIndexAPStep st p) (j, acc) cs =
      (j / (Nat.GeneralizedAP.mk cs).prodSize,
        acc + (Nat.GeneralizedAP.listSum cs)[j % (Nat.GeneralizedAP.mk cs).prodSize]'(by
          rw [listSum_length]; exact Nat.mod_lt j (prodSize_pos cs))) := by
  induction cs with
  | nil =>
      simp only [List.foldr_nil, Nat.GeneralizedAP.prodSize_nil, Nat.div_one, Nat.mod_one,
        Nat.GeneralizedAP.listSum_nil, List.getElem_cons_zero, Nat.add_zero]
  | cons p cs ih =>
      rw [List.foldr_cons, ih]
      let P := (Nat.GeneralizedAP.mk cs).prodSize; let s := p.bound + 1
      have hprod_cons : (Nat.GeneralizedAP.mk (p :: cs)).prodSize = s * P :=
        Nat.GeneralizedAP.prodSize_cons p cs
      have hP := prodSize_pos cs; have hs : 0 < s := by omega
      have hrem : (j / P) / s = j / (s * P) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm P s]
      have hj0 := Nat.mod_lt j (Nat.mul_pos hs hP)
      have hj0' : j % (Nat.GeneralizedAP.mk (p :: cs)).prodSize <
          (Nat.GeneralizedAP.mk (p :: cs)).prodSize := by
        rw [hprod_cons]; exact hj0
      have hmodP : (j % (s * P)) % P = j % P := Nat.mod_mod_of_dvd j (dvd_mul_left P s)
      have hdivP : (j % (s * P)) / P = (j / P) % s := by
        have h1 := Nat.div_add_mod j (s * P); have h2 := Nat.div_add_mod (j % (s * P)) P
        have hlt := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hj0 (Nat.mul_comm s P))
        have h3 : j = P * ((j / (s * P)) * s + (j % (s * P)) / P) + (j % (s * P)) % P := by
          linarith
        have hjdiv : j / P = (j / (s * P)) * s + (j % (s * P)) / P := by
          conv_lhs => rw [h3]
          rw [Nat.mul_add_div hP, Nat.div_eq_of_lt (Nat.mod_lt _ hP), Nat.add_zero]
        rw [hjdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
      simp only [gapIndexAPStep, Prod.mk.injEq]
      refine ⟨by rw [hprod_cons]; exact hrem, ?_⟩
      have hlen1 : j % P < (Nat.GeneralizedAP.listSum cs).length := by
        rw [listSum_length]; exact Nat.mod_lt j hP
      have hlen3 : j % (s * P) % P < (Nat.GeneralizedAP.listSum cs).length := by
        rw [listSum_length]; exact Nat.mod_lt _ hP
      rw [gap_listSum_cons_getElem p cs hj0']
      have hdiv_eq : j % (Nat.GeneralizedAP.mk (p :: cs)).prodSize / P = (j / P) % s := by
        rw [hprod_cons]; exact hdivP
      have hmod_eq : j % (Nat.GeneralizedAP.mk (p :: cs)).prodSize % P = j % P := by
        rw [hprod_cons]; exact hmodP
      have hcsEq : (Nat.GeneralizedAP.listSum cs)[j % (Nat.GeneralizedAP.mk (p :: cs)).prodSize %
          (Nat.GeneralizedAP.mk cs).prodSize]'(by rw [listSum_length]; exact Nat.mod_lt _ hP) =
          (Nat.GeneralizedAP.listSum cs)[j % P]'hlen1 :=
        getElem_congr_idx hmod_eq (by rw [listSum_length]; exact Nat.mod_lt _ hP) hlen1
      rw [show j % (Nat.GeneralizedAP.mk (p :: cs)).prodSize /
          (Nat.GeneralizedAP.mk cs).prodSize = (j / P) % s from hdiv_eq, hcsEq]
      dsimp only [P, s]; ring

private theorem gapIndexFoldr_snd_ge (cs : List Nat.ArithProg) (j acc : ℕ) :
    acc ≤ (List.foldr (fun p st => gapIndexAPStep st p) (j, acc) cs).2 := by
  rw [gapIndexFoldr_eq]; omega

/-- Mixed-radix algebraic program computing `g.toList[j]` from `encodeGAP g` and `j`
without expanding `g.toList`. -/
public def gapIndexProg :
    Computability.IntAlgProg (.prod (.list (.prod .nat (.prod .nat .nat))) .nat) .nat where
  expr x :=
    .letBind (.fst x) fun comps => .letBind (.snd x) fun j =>
    .letBind (.listReverse comps) fun revComps => .letBind (.natLit 0) fun zero =>
    .letBind (.pair j zero) fun init =>
    .letBind (.listFoldl revComps init fun st p =>
      .letBind (.fst st) fun rem => .letBind (.snd st) fun acc =>
      .letBind (.fst p) fun a => .letBind (.snd p) fun bc =>
      .letBind (.fst bc) fun b => .letBind (.snd bc) fun c =>
      .letBind (.natLit 1) fun one => .letBind (.natAdd c one) fun sz =>
      .letBind (.natMod rem sz) fun digit => .letBind (.natDiv rem sz) fun rem' =>
      .letBind (.natMul digit b) fun prod => .letBind (.natAdd a prod) fun term =>
      .letBind (.natAdd acc term) fun acc' => .pair rem' acc') fun final => .snd final

private theorem encodeGAP_eq_cons_append {g : Nat.GeneralizedAP}
    {prefRaw sufRaw : List (ℕ × ℕ × ℕ)} (h : (encodeGAP g).reverse = prefRaw ++ sufRaw) :
    ∃ cs₁ cs₂ : List Nat.ArithProg, g.components = cs₁ ++ cs₂ ∧
      encodeGAP ⟨cs₁⟩ = sufRaw.reverse ∧ encodeGAP ⟨cs₂⟩ = prefRaw.reverse := by
  have hrev : encodeGAP g = sufRaw.reverse ++ prefRaw.reverse := by
    simpa only [List.reverse_reverse, List.reverse_append] using congrArg List.reverse h
  let k := sufRaw.length
  refine ⟨g.components.take k, g.components.drop k, (List.take_append_drop k g.components).symm,
    ?_, ?_⟩
  · have ht := congrArg (List.take k) hrev; rw [encodeGAP_def] at ht
    simp only [← List.map_take] at ht
    rw [encodeGAP_def, ht, List.take_left' sufRaw.length_reverse]
  · have hd := congrArg (List.drop k) hrev; rw [encodeGAP_def] at hd
    simp only [← List.map_drop] at hd
    rw [encodeGAP_def, hd, List.drop_left' sufRaw.length_reverse]

private theorem list_map_eq_append_cons {α β : Type*} (f : α → β) {xs : List α}
    {pref suf : List β} {y : β} (h : xs.map f = pref ++ y :: suf) :
    ∃ pref₀ suf₀ : List α, ∃ x : α,
      xs = pref₀ ++ x :: suf₀ ∧ pref = pref₀.map f ∧ y = f x ∧ suf = suf₀.map f := by
  induction pref generalizing xs with
  | nil => cases xs with
    | nil => simp only [List.map_nil, List.nil_append] at h; cases h
    | cons x xs' =>
        simp only [List.map_cons, List.nil_append, List.cons.injEq] at h
        exact ⟨[], xs', x, rfl, rfl, h.1.symm, h.2.symm⟩
  | cons _ pref' ih => cases xs with
    | nil => simp only [List.map_nil, List.cons_append] at h; cases h
    | cons x₀ xs' =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
        rcases ih h.2 with ⟨pref₀, suf₀, x, hxs, hpref, hy, hsuf⟩
        exact ⟨x₀ :: pref₀, suf₀, x, by rw [hxs]; rfl, by simp only [List.map_cons, h.1, hpref],
          hy, hsuf⟩

private theorem foldl_gapIndexStep_bound {g : Nat.GeneralizedAP} {j : ℕ}
    (hj : j < g.prodSize) {prefRaw sufRaw : List (ℕ × ℕ × ℕ)}
    (hsplit : (encodeGAP g).reverse = prefRaw ++ sufRaw) :
    (prefRaw.foldl gapIndexStep (j, 0)).2 ≤
      g.toList[j]'(by rw [gap_toList_length]; exact hj) := by
  rcases encodeGAP_eq_cons_append hsplit with ⟨cs₁, cs₂, hcomp, _, hpref⟩
  have h1 : prefRaw.foldl gapIndexStep (j, 0) =
      List.foldr (fun p acc => gapIndexAPStep acc p) (j, 0) cs₂ := by
    rw [show prefRaw = (encodeGAP ⟨cs₂⟩).reverse by rw [hpref, List.reverse_reverse]]
    exact gapIndexFoldl_eq_foldr cs₂ (j, 0)
  have h2 : g.toList[j]'(by rw [gap_toList_length]; exact hj) =
      (List.foldr (fun p acc => gapIndexAPStep acc p) (j, 0) g.components).2 := by
    rw [gap_toList_getElem g hj, gapIndexFoldr_eq, Nat.zero_add]
    exact getElem_congr_idx (Nat.mod_eq_of_lt hj).symm _ _
  rw [h1, h2, hcomp, List.foldr_append]; exact gapIndexFoldr_snd_ge cs₁ _ _

/-- Evaluation and tight `fastIntOpCost` complexity bound for `gapIndexProg`. -/
public theorem gapIndexProg_evalAndCost_fast {g : Nat.GeneralizedAP} {j M : ℕ}
    (hj : j < g.prodSize)
    (hM : ∀ p ∈ g.components, p.start ≤ M ∧ p.step ≤ M ∧ p.bound ≤ M)
    (hSum : g.toList[j]'(by rw [gap_toList_length]; exact hj) ≤ M) :
    intEvalAndCost (gapIndexProg.expr (toGapSem (encodeGAP g), { down := j }))
      { down := g.toList[j]'(by rw [gap_toList_length]; exact hj) }
      (24 * (g.dim + 1) * fastIntOpCost (M + j + 2) (M + j + 2)) := by
  have hjLen : j < g.toList.length := by rw [gap_toList_length]; exact hj
  let F := fastIntOpCost (M + j + 2) (M + j + 2)
  have hF1 := fastIntOpCost_ge_one (M + j + 2) (M + j + 2)
  let revRaw := (encodeGAP g).reverse
  have hRevM : ∀ x ∈ revRaw, x.1 ≤ M ∧ x.2.1 ≤ M ∧ x.2.2 ≤ M := fun x hx => by
    rw [List.mem_reverse, encodeGAP_def] at hx
    rcases List.mem_map.1 hx with ⟨p, hp, rfl⟩; exact hM p hp
  let Inv (pref : List (ValTy.Sem ℚ (.prod .nat (.prod .nat .nat))))
      (stSem : ValTy.Sem ℚ (.prod .nat .nat)) : Prop :=
    ∃ prefRaw sufRaw : List (ℕ × ℕ × ℕ), revRaw = prefRaw ++ sufRaw ∧ pref = toGapSem prefRaw ∧
      let st := prefRaw.foldl gapIndexStep (j, 0)
      stSem = ({ down := st.1 }, { down := st.2 }) ∧ st.1 ≤ j ∧ st.2 ≤ M
  have hInv0 : Inv [] ({ down := j }, { down := 0 }) :=
    ⟨[], revRaw, rfl, by rw [toGapSem_def, List.map_nil], rfl, le_rfl, Nat.zero_le M⟩
  let stepExpr : ValTy.Sem ℚ (.prod .nat .nat) →
      ValTy.Sem ℚ (.prod .nat (.prod .nat .nat)) → AlgExpr (ValTy.Sem ℚ) (.prod .nat .nat) :=
    fun st p =>
      .letBind (.fst st) fun rem => .letBind (.snd st) fun acc =>
      .letBind (.fst p) fun a => .letBind (.snd p) fun bc =>
      .letBind (.fst bc) fun b => .letBind (.snd bc) fun c =>
      .letBind (.natLit 1) fun one => .letBind (.natAdd c one) fun sz =>
      .letBind (.natMod rem sz) fun digit => .letBind (.natDiv rem sz) fun rem' =>
      .letBind (.natMul digit b) fun prod => .letBind (.natAdd a prod) fun term =>
      .letBind (.natAdd acc term) fun acc' => .pair rem' acc'
  have hStep : ∀ pref x suf accSem, (toGapSem revRaw) = pref ++ x :: suf → Inv pref accSem →
      ∃ accSem', Inv (pref ++ [x]) accSem' ∧
        intEvalAndCost (stepExpr accSem x) accSem' (14 * F) := by
    intro pref x suf accSem hEq ⟨prefRaw, sufRaw, hSplit, hPref, hStEq, hRemLe, _⟩; subst hPref
    let fSem : ℕ × ℕ × ℕ → ValTy.Sem ℚ (.prod .nat (.prod .nat .nat)) :=
      fun y => ({ down := y.1 }, { down := y.2.1 }, { down := y.2.2 })
    rw [toGapSem_def] at hEq
    rcases list_map_eq_append_cons fSem hEq with ⟨pref₀, suf₀, y, hRawEq, hPrefEq, rfl, _⟩
    have hPrefRawEq : prefRaw = pref₀ := by
      have hl : prefRaw.length = pref₀.length := by
        have h1 := congrArg List.length hPrefEq
        rw [toGapSem_def] at h1; simp only [List.length_map] at h1; exact h1
      have hp1 : (pref₀ ++ y :: suf₀).take pref₀.length = pref₀ := List.take_left' rfl
      have hp2 : (prefRaw ++ sufRaw).take prefRaw.length = prefRaw := List.take_left' rfl
      rw [← hRawEq, ← hl] at hp1; rw [← hSplit] at hp2; exact hp2.symm.trans hp1
    rcases hRevM y (by rw [hRawEq]; exact List.mem_append_right _ List.mem_cons_self) with
      ⟨haM, hbM, hcM⟩
    let st := prefRaw.foldl gapIndexStep (j, 0); let st' := gapIndexStep st y
    have hSplit' : revRaw = (prefRaw ++ [y]) ++ suf₀ := by
      rw [hPrefRawEq]
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hRawEq
    have hFold' : (prefRaw ++ [y]).foldl gapIndexStep (j, 0) = st' := by
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hSum' : st'.2 ≤ M := by
      rw [← hFold']; exact le_trans (foldl_gapIndexStep_bound hj hSplit') hSum
    have hDigitLeJ : st.1 % (y.2.2 + 1) ≤ j := le_trans (Nat.mod_le _ _) hRemLe
    have hDigitLeM : st.1 % (y.2.2 + 1) ≤ M :=
      Nat.le_of_lt_succ (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.succ_le_succ hcM))
    have hSumParts : st.2 ≤ M ∧ (st.1 % (y.2.2 + 1)) * y.2.1 ≤ M ∧
        y.1 + (st.1 % (y.2.2 + 1)) * y.2.1 ≤ M := by
      have : st.2 + (y.1 + (st.1 % (y.2.2 + 1)) * y.2.1) ≤ M :=
        hSum'; exact ⟨by omega, by omega, by omega⟩
    refine ⟨({ down := st'.1 }, { down := st'.2 }), ⟨prefRaw ++ [y], suf₀, hSplit', by
      rw [toGapSem_def, toGapSem_def]; simp only [List.map_append, List.map_cons, List.map_nil]
      rfl, by rw [hFold'], by rw [hFold']; exact le_trans (Nat.div_le_self _ _) hRemLe,
      by rw [hFold']; exact hSum'⟩, ?_⟩
    rw [hStEq]; apply intEvalAndCost.mono
    · dsimp only [stepExpr, fSem]
      apply intEvalAndCost_let_fst; apply intEvalAndCost_let_snd; apply intEvalAndCost_let_fst
      apply intEvalAndCost_let_snd; apply intEvalAndCost_let_fst; apply intEvalAndCost_let_snd
      apply intEvalAndCost_let_natLit; apply intEvalAndCost_let_natAdd
      apply intEvalAndCost_let_natMod; apply intEvalAndCost_let_natDiv
      apply intEvalAndCost_let_natMul; apply intEvalAndCost_let_natAdd
      apply intEvalAndCost_let_natAdd; exact intEvalAndCost_pair _ _
    · have hst1_le : st.1 ≤ j := hRemLe
      have h2 := bitLen_le_fastIntOpCost (by omega : y.2.2 ≤ M + j + 2) (by omega : 1 ≤ M + j + 2)
      have h3 : fastIntOpCost st.1 (y.2.2 + 1) ≤ F := int_fastIntOpCost_mono (by omega) (by omega)
      have h4 : fastIntOpCost (st.1 % (y.2.2 + 1)) y.2.1 ≤ F :=
        int_fastIntOpCost_mono (by omega) (by omega)
      have h5 := bitLen_le_fastIntOpCost (by omega : y.1 ≤ M + j + 2)
        (by omega : (st.1 % (y.2.2 + 1)) * y.2.1 ≤ M + j + 2)
      have h6 := bitLen_le_fastIntOpCost (by omega : st.2 ≤ M + j + 2)
        (by omega : y.1 + (st.1 % (y.2.2 + 1)) * y.2.1 ≤ M + j + 2)
      have hbl1 : bitLen 1 = 1 := bitLen_one
      dsimp only [st] at hst1_le h3 h4 h5 h6 hSumParts hDigitLeJ hDigitLeM hRemLe; omega
  rcases intEvalAndCost_listFoldl_const (toGapSem revRaw) (14 * F)
      ({ down := j }, { down := 0 }) stepExpr Inv hInv0 hStep with
    ⟨finalSem, ⟨prefRaw, sufRaw, hSplit, hPrefEq, hStEq, _, _⟩, hFoldCost⟩
  have hLenEq : prefRaw.length = revRaw.length := by
    have h1 := congrArg List.length hPrefEq
    rw [toGapSem_def, toGapSem_def] at h1; simp only [List.length_map] at h1; exact h1.symm
  have hSufNil : sufRaw = [] := List.eq_nil_of_length_eq_zero (by
    have h1 := congrArg List.length hSplit; rw [List.length_append, hLenEq] at h1; omega)
  subst hSufNil; rw [List.append_nil] at hSplit
  have hFoldFinal : (prefRaw.foldl gapIndexStep (j, 0)).2 = g.toList[j]'hjLen := by
    rw [← hSplit, show revRaw = (encodeGAP ⟨g.components⟩).reverse from rfl,
      gapIndexFoldl_eq_foldr, gapIndexFoldr_eq, Nat.zero_add, gap_toList_getElem g hj]
    exact getElem_congr_idx (Nat.mod_eq_of_lt hj) _ _
  rw [hFoldFinal] at hStEq
  have hBound : 1 + (1 + ((toGapSem (encodeGAP g)).length + 1 + (bitLen 0 + (1 +
      (1 + (toGapSem revRaw).length * (1 + 14 * F) + 1))))) ≤ 24 * (g.dim + 1) * F := by
    have h1 : (toGapSem (encodeGAP g)).length = g.dim := by
      rw [toGapSem_def, encodeGAP_def, List.length_map, List.length_map,
        Nat.GeneralizedAP.dim_eq_length]
    have h2 : (toGapSem revRaw).length = g.dim := by
      rw [toGapSem_def, List.length_map, List.length_reverse, encodeGAP_def, List.length_map,
        Nat.GeneralizedAP.dim_eq_length]
    rw [h1, h2, bitLen_zero]; nlinarith
  refine intEvalAndCost.mono ?_ hBound
  refine intEvalAndCost_let_fst (intEvalAndCost_let_snd
    (intEvalAndCost_letBind (intEvalAndCost_listReverse (toGapSem (encodeGAP g))) ?_))
  rw [show (toGapSem (encodeGAP g)).reverse = toGapSem revRaw by
    rw [toGapSem_def, toGapSem_def, List.map_reverse]]
  refine intEvalAndCost_let_natLit (intEvalAndCost_let_pair (intEvalAndCost_letBind hFoldCost ?_))
  rw [hStEq]; exact intEvalAndCost_snd _ _

/-- Evaluation and `O(g.dim * (bitLen (M + j + 2))^3)` bit-cost bound for `gapIndexProg`. -/
public theorem gapIndexProg_evalAndCost {g : Nat.GeneralizedAP} {j M : ℕ}
    (hj : j < g.prodSize)
    (hM : ∀ p ∈ g.components, p.start ≤ M ∧ p.step ≤ M ∧ p.bound ≤ M)
    (hSum : g.toList[j]'(by rw [gap_toList_length]; exact hj) ≤ M) :
    intEvalAndCost (gapIndexProg.expr (toGapSem (encodeGAP g), { down := j }))
      { down := g.toList[j]'(by rw [gap_toList_length]; exact hj) }
      (24 * (g.dim + 1) * bitLen (M + j + 2) ^ 3) :=
  intEvalAndCost.mono (gapIndexProg_evalAndCost_fast hj hM hSum)
    (Nat.mul_le_mul_left _ (int_fastIntOpCost_le_cube le_rfl le_rfl))

/-! ## Interval Product Program (`gapIntIntervalProg`) and Subprogram (`factorDiffProg`) -/

/-- Algebraic program evaluating `∏ i ∈ [a, b], intDiffSeq1 S.toList T.toList i mod d`
via GAP preprocessing and BSGS interval products. -/
public def gapIntIntervalProg (S T : Nat.GeneralizedAP) :
    Computability.IntAlgProg (.prod .nat (.prod .nat .nat)) .nat where
  expr x :=
    .letBind (.fst x) fun d => .letBind (.snd x) fun ab =>
    .letBind (.fst ab) fun a => .letBind (.snd ab) fun b =>
    .letBind (gapCodeExpr (encodeGAP S)) fun sCode => .letBind (.pair d sCode) fun dsArg =>
    .letBind (intGapPreprocessProg.expr dsArg) fun sMods =>
    .letBind (gapCodeExpr (encodeGAP T)) fun tCode => .letBind (.pair d tCode) fun dtArg =>
    .letBind (intGapPreprocessProg.expr dtArg) fun tMods =>
    .letBind (.natLit 1) fun one => .letBind (.natSub a one) fun a0 =>
    .letBind (.natSub b one) fun b0 => .letBind (.pair sMods tMods) fun stMods =>
    .letBind (.pair a0 b0) fun ab0 => .letBind (.pair stMods ab0) fun inner =>
    .letBind (.pair d inner) fun bsgsArg => intBsgsIntervalProg.expr bsgsArg

private theorem strongDivisorPair_bitLen_M_le {n : ℕ} {α β : ℝ}
    (hn : 1 ≤ n) (hα : 0 ≤ α) :
    (bitLen (⌊Real.exp ((n : ℝ) ^ α)⌋₊ + ⌊(n : ℝ) ^ β⌋₊) : ℝ) ≤
      7 * ((⌈β⌉₊ : ℝ) + 2) * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) := by
  let K₁ := ⌊Real.exp ((n : ℝ) ^ α)⌋₊; let K₂ := ⌊(n : ℝ) ^ β⌋₊
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hna1 := Real.one_le_rpow hn1 hα; have hlog1 := one_le_log_add_two hn
  have hbl1 : (bitLen K₁ : ℝ) ≤ 2 * (n : ℝ) ^ α + 1 := by
    by_cases hk : K₁ = 0
    · rw [hk, bitLen_zero]; push_cast; linarith
    · exact int_bitLen_le_of_le_exp (Nat.pos_of_ne_zero hk) (Nat.floor_le (Real.exp_pos _).le)
  have hbl2 : (bitLen K₂ : ℝ) ≤ 4 * ((⌈β⌉₊ : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
    have hk2 : (K₂ : ℝ) ≤ 3 * (n : ℝ) ^ β := by
      linarith [Nat.floor_le (by positivity : 0 ≤ (n : ℝ) ^ β)]
    have h4 := int_bitLen_le_four_mul_log_add_two K₂
    have hl := int_log_add_two_le_ceil_mul_log hn (Nat.cast_nonneg K₂) hk2
    push_cast at hl; linarith
  have hsum : (bitLen (K₁ + K₂) : ℝ) ≤ (bitLen K₁ : ℝ) + (bitLen K₂ : ℝ) := by
    exact_mod_cast bitLen_add_le K₁ K₂
  have hceil1 : (1 : ℝ) ≤ (⌈β⌉₊ : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) ⌈β⌉₊]
  have h1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hceil1 hna1) hlog1
  have h2 : (n : ℝ) ^ α ≤ ((⌈β⌉₊ : ℝ) + 2) * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) :=
    calc (n : ℝ) ^ α = 1 * (n : ℝ) ^ α * 1 := by ring
      _ ≤ ((⌈β⌉₊ : ℝ) + 2) * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) := by gcongr
  have h4 : ((⌈β⌉₊ : ℝ) + 2) * Real.log ((n : ℝ) + 2) ≤
      ((⌈β⌉₊ : ℝ) + 2) * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) :=
    calc ((⌈β⌉₊ : ℝ) + 2) * Real.log ((n : ℝ) + 2) =
          ((⌈β⌉₊ : ℝ) + 2) * 1 * Real.log ((n : ℝ) + 2) := by ring
      _ ≤ ((⌈β⌉₊ : ℝ) + 2) * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) := by gcongr
  linarith

private theorem strongDivisorPair_gapCode_cost {n : ℕ} {α β δ : ℝ}
    {g : Nat.GeneralizedAP} (hn : 1 ≤ n) (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (hDim : (g.dim : ℝ) ≤ (n : ℝ) ^ δ) (hProd : (g.prodSize : ℝ) ≤ (n : ℝ) ^ β)
    (hComps : ∀ p ∈ g.components,
      0 < p.step ∧ (p.start : ℝ) ≤ Real.exp ((n : ℝ) ^ α) ∧ (p.step : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) :
    let K := ⌊Real.exp ((n : ℝ) ^ α)⌋₊ + ⌊(n : ℝ) ^ β⌋₊
    (∀ x ∈ encodeGAP g, x.1 ≤ K ∧ x.2.1 ≤ K ∧ x.2.2 ≤ K) ∧
      ((1 + 6 * (encodeGAP g).length * bitLen K : ℕ) : ℝ) ≤
        50 * ((⌈β⌉₊ : ℝ) + 2) * (n : ℝ) ^ (α + δ) * Real.log ((n : ℝ) + 2) := by
  let K₁ := ⌊Real.exp ((n : ℝ) ^ α)⌋₊; let K₂ := ⌊(n : ℝ) ^ β⌋₊; let K := K₁ + K₂
  have hMem : ∀ x ∈ encodeGAP g, x.1 ≤ K ∧ x.2.1 ≤ K ∧ x.2.2 ≤ K := fun x hx => by
    rw [encodeGAP_def] at hx; rcases List.mem_map.1 hx with ⟨p, hp, rfl⟩
    rcases hComps p hp with ⟨_, hs, hst⟩
    have hb : (p.bound : ℝ) ≤ (g.prodSize : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ p.bound) (arithProg_bound_le_prodSize hp)
    exact ⟨le_trans (Nat.le_floor hs) (Nat.le_add_right _ _),
      le_trans (Nat.le_floor hst) (Nat.le_add_right _ _),
      le_trans (Nat.le_floor (le_trans hb hProd)) (Nat.le_add_left _ _)⟩
  have hblK := strongDivisorPair_bitLen_M_le (β := β) hn hα
  have hlen : ((encodeGAP g).length : ℝ) = (g.dim : ℝ) := by
    rw [encodeGAP_def, List.length_map, Nat.GeneralizedAP.dim_eq_length]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1nad := Real.one_le_rpow hn1 (add_nonneg hα hδ); have hlog1 := one_le_log_add_two hn
  have hceil1 : (1 : ℝ) ≤ (⌈β⌉₊ : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) ⌈β⌉₊]
  have h1le := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hceil1 h1nad) hlog1
  have hmul : (g.dim : ℝ) * (bitLen K : ℝ) ≤
      7 * ((⌈β⌉₊ : ℝ) + 2) * (n : ℝ) ^ (α + δ) * Real.log ((n : ℝ) + 2) := by
    calc (g.dim : ℝ) * (bitLen K : ℝ) ≤ (n : ℝ) ^ δ *
          (7 * ((⌈β⌉₊ : ℝ) + 2) * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2)) := by gcongr
      _ = 7 * ((⌈β⌉₊ : ℝ) + 2) * ((n : ℝ) ^ α * (n : ℝ) ^ δ) * Real.log ((n : ℝ) + 2) := by ring
      _ = 7 * ((⌈β⌉₊ : ℝ) + 2) * (n : ℝ) ^ (α + δ) * Real.log ((n : ℝ) + 2) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ))]
  refine ⟨hMem, ?_⟩; push_cast; rw [hlen]; linarith

private theorem prod_intDiffSeq1_eq (sList tList : List ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∏ i ∈ Finset.Icc a b, intDiffSeq1 sList tList i) =
      ∏ i ∈ Finset.Icc (a - 1) (b - 1), intDiffSeq sList tList i := by
  refine Finset.prod_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ _; rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
  · intro i _; rw [intDiffSeq1_def]

private theorem strongDivisorPair_small_bitLen_le {n x : ℕ} {β : ℝ}
    (hn : 1 ≤ n) (hx : (x : ℝ) ≤ 3 * (n : ℝ) ^ (2 * β)) :
    (bitLen x : ℝ) ≤ 4 * ((⌈2 * β⌉₊ : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
  have h4 := int_bitLen_le_four_mul_log_add_two x
  have hl := int_log_add_two_le_ceil_mul_log hn (Nat.cast_nonneg x) hx
  push_cast at hl; linarith

private theorem sdp_U_bounds {n : ℕ} {α β δ Ck B : ℝ}
    (hn : 1 ≤ n) (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (hCk : ((⌈2 * β⌉₊ : ℝ) + 2) ≤ Ck) (hcb : ((⌈β⌉₊ : ℝ) + 2) ≤ Ck) (hB1 : 1 ≤ B) :
    let U := Ck ^ 3 * B ^ 2 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Real.log ((n : ℝ) + 2) ^ 3
    1 ≤ U ∧ Ck * Real.log ((n : ℝ) + 2) ≤ U ∧
      ((⌈β⌉₊ : ℝ) + 2) * (n : ℝ) ^ (α + δ) * Real.log ((n : ℝ) + 2) ≤ U ∧
      ((⌈β⌉₊ : ℝ) + 2) * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) ≤ U ∧
      Ck ^ 3 * Real.log ((n : ℝ) + 2) ^ 3 ≤ U := by
  intro U
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog1 := one_le_log_add_two hn; have h1nad := Real.one_le_rpow hn1 (add_nonneg hα hδ)
  have hnd1 := Real.one_le_rpow hn1 hδ
  have hSum : 1 ≤ (n : ℝ) ^ (α + δ) + (n : ℝ) ^ β := by
    linarith [show (0 : ℝ) ≤ (n : ℝ) ^ β by positivity]
  have hcb1 : (1 : ℝ) ≤ (⌈β⌉₊ : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) ⌈β⌉₊]
  have hCk1 : 1 ≤ Ck := le_trans hcb1 hcb
  have hLog3 : Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) ^ 3 :=
    (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (n := 2) hlog1)).trans_eq (by ring)
  have hcb3 : (⌈β⌉₊ : ℝ) + 2 ≤ Ck ^ 3 := le_trans hcb (by nlinarith [hCk1, sq_nonneg Ck])
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB1
  have hCk3 : Ck ≤ Ck ^ 3 := by nlinarith [hCk1, sq_nonneg Ck]
  have hna : (n : ℝ) ^ α ≤ (n : ℝ) ^ (α + δ) :=
    (le_mul_of_one_le_right (by positivity) hnd1).trans_eq
      (by rw [← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ))])
  have hNadS : (n : ℝ) ^ (α + δ) ≤ (n : ℝ) ^ (α + δ) + (n : ℝ) ^ β := by
    linarith [show (0 : ℝ) ≤ (n : ℝ) ^ β by positivity]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [U]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCk1) hB2) hSum) (one_le_pow₀ hlog1)
  · calc Ck * Real.log ((n : ℝ) + 2) = Ck * 1 * 1 * Real.log ((n : ℝ) + 2) := by ring
      _ ≤ U := by dsimp only [U]; gcongr
  · calc ((⌈β⌉₊ : ℝ) + 2) * (n : ℝ) ^ (α + δ) * Real.log ((n : ℝ) + 2)
        = ((⌈β⌉₊ : ℝ) + 2) * 1 * (n : ℝ) ^ (α + δ) * Real.log ((n : ℝ) + 2) := by ring
      _ ≤ U := by dsimp only [U]; gcongr
  · calc ((⌈β⌉₊ : ℝ) + 2) * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2)
        = ((⌈β⌉₊ : ℝ) + 2) * 1 * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) := by ring
      _ ≤ U := by dsimp only [U]; gcongr; exact le_trans hna hNadS
  · calc Ck ^ 3 * Real.log ((n : ℝ) + 2) ^ 3 = Ck ^ 3 * 1 * 1 * Real.log ((n : ℝ) + 2) ^ 3 := by
          ring
      _ ≤ U := by dsimp only [U]; gcongr

private theorem strongDivisorPair_prodSize_le {n : ℕ} {β : ℝ} {S T : Nat.GeneralizedAP}
    (hn : 1 ≤ n) (hProdS : (S.prodSize : ℝ) ≤ (n : ℝ) ^ β)
    (hProdT : (T.prodSize : ℝ) ≤ (n : ℝ) ^ β) :
    (S.prodSize : ℝ) * (T.prodSize : ℝ) ≤ 3 * (n : ℝ) ^ (2 * β) := by
  have h1 := mul_le_mul hProdS hProdT (Nat.cast_nonneg _) (by positivity)
  rw [rpow_two_mul hn β] at h1; linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (2 * β) by positivity]

/-- Evaluation and bit-cost bound for `gapIntIntervalProg` under `IsStrongDivisorPair`. -/
public theorem gapIntIntervalProg_spec
    {n d a b : ℕ} {α β δ : ℝ} {S T : Nat.GeneralizedAP}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (hPair : IsStrongDivisorPair n α β δ S T)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ S.prodSize * T.prodSize) :
    (gapIntIntervalProg S T).evalInt (d, a, b) =
        (∏ i ∈ Finset.Icc a b, intDiffSeq1 S.toList T.toList i) % d ∧
      ((gapIntIntervalProg S T).bitCostInt (d, a, b) : ℝ) ≤
        400000 * ((⌈α⌉₊ : ℝ) + (⌈2 * β⌉₊ : ℝ) + 2) ^ 3 * (bitLen d : ℝ) ^ 2 *
          ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Real.log ((n : ℝ) + 2) ^ 3 := by
  have hPairCopy := isStrongDivisorPair_iff.mp hPair
  rcases hPairCopy with ⟨_, _, hDimS, hDimT, hCS, hCT, _, _, hProdS, hProdT, _⟩
  let K := ⌊Real.exp ((n : ℝ) ^ α)⌋₊ + ⌊(n : ℝ) ^ β⌋₊
  have hCodeS := strongDivisorPair_gapCode_cost hn hα hδ hDimS hProdS hCS
  have hCodeT := strongDivisorPair_gapCode_cost hn hα hδ hDimT hProdT hCT
  rcases intGapPreprocessProg_bitCost_strongDivisorPair hn hd hα hβ hδ hPair with
    ⟨⟨hEvalS, hCostS⟩, ⟨hEvalT, hCostT⟩⟩
  rcases intBsgsIntervalProg_bitCost_strongDivisorPair hn hd hβ hPair (by omega : a - 1 ≤ b - 1)
    (by have := prodSize_pos S.components; have := prodSize_pos T.components; omega) with
    ⟨hEvalB, hCostB⟩
  push_cast at hCostS hCostT hCostB
  let sMods := List.map (fun x => x % d) S.toList; let tMods := List.map (fun x => x % d) T.toList
  let cs := 1 + 6 * (encodeGAP S).length * bitLen K
  let ct := 1 + 6 * (encodeGAP T).length * bitLen K
  let bs := intGapPreprocessProg.bitCostInt (d, encodeGAP S)
  let bt := intGapPreprocessProg.bitCostInt (d, encodeGAP T)
  let bb := intBsgsIntervalProg.bitCostInt (d, (sMods, tMods), a - 1, b - 1)
  let Btotal := 1 + (1 + (1 + (1 + (cs + (1 + (bs + (ct + (1 + (bt + (bitLen 1 +
    (max (bitLen a) (bitLen 1) + (max (bitLen b) (bitLen 1) +
      (1 + (1 + (1 + (1 + bb))))))))))))))))
  have hProg := int_prog_of_evalAndCost (gapIntIntervalProg S T) (d, (a, b))
    ((∏ i ∈ Finset.Icc (a - 1) (b - 1), intDiffSeq S.toList T.toList i) % d) Btotal (by
      change intEvalAndCost
        ((gapIntIntervalProg S T).expr ({ down := d }, ({ down := a }, { down := b })))
        { down := (∏ i ∈ Finset.Icc (a - 1) (b - 1), intDiffSeq S.toList T.toList i) % d }
        Btotal
      dsimp only [gapIntIntervalProg]
      refine intEvalAndCost_let_fst (intEvalAndCost_let_snd
        (intEvalAndCost_let_fst (intEvalAndCost_let_snd ?_)))
      refine intEvalAndCost_letBind (gapCodeExpr_spec hCodeS.1) (intEvalAndCost_let_pair ?_)
      refine intEvalAndCost_letBind
        (intEvalAndCost_prog intGapPreprocessProg (d, encodeGAP S) sMods bs hEvalS le_rfl) ?_
      refine intEvalAndCost_letBind (gapCodeExpr_spec hCodeT.1) (intEvalAndCost_let_pair ?_)
      refine intEvalAndCost_letBind
        (intEvalAndCost_prog intGapPreprocessProg (d, encodeGAP T) tMods bt hEvalT le_rfl) ?_
      refine intEvalAndCost_let_natLit (intEvalAndCost_let_natSub
        (intEvalAndCost_let_natSub (intEvalAndCost_let_pair (intEvalAndCost_let_pair
        (intEvalAndCost_let_pair (intEvalAndCost_let_pair ?_))))))
      exact intEvalAndCost_prog intBsgsIntervalProg (d, (sMods, tMods), a - 1, b - 1) _ bb
        hEvalB le_rfl)
  refine ⟨by rw [hProg.1, prod_intDiffSeq1_eq S.toList T.toList ha hab], ?_⟩
  have hlog1 := one_le_log_add_two hn
  have hbd1 : (1 : ℝ) ≤ (bitLen d : ℝ) := by exact_mod_cast bitLen_pos d
  let Ck : ℝ := (⌈α⌉₊ : ℝ) + (⌈2 * β⌉₊ : ℝ) + 2
  have hca : (⌈α⌉₊ : ℝ) + 2 ≤ Ck := by dsimp only [Ck]; linarith [Nat.cast_nonneg (α := ℝ) ⌈2 * β⌉₊]
  have hcb : (⌈β⌉₊ : ℝ) + 2 ≤ Ck := by
    have : (⌈β⌉₊ : ℝ) ≤ (⌈2 * β⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_mono (by linarith)
    dsimp only [Ck]; linarith [Nat.cast_nonneg (α := ℝ) ⌈α⌉₊]
  have hc2b : (⌈2 * β⌉₊ : ℝ) + 2 ≤ Ck := by
    dsimp only [Ck]; linarith [Nat.cast_nonneg (α := ℝ) ⌈α⌉₊]
  have hST := strongDivisorPair_prodSize_le hn hProdS hProdT
  have hbR : (b : ℝ) ≤ 3 * (n : ℝ) ^ (2 * β) := le_trans (by exact_mod_cast hb) hST
  have haR : (a : ℝ) ≤ 3 * (n : ℝ) ^ (2 * β) := le_trans (by exact_mod_cast hab) hbR
  rcases sdp_U_bounds (n := n) (α := α) (β := β) (δ := δ) (Ck := Ck) (B := (bitLen d : ℝ))
    hn hα hδ hc2b hcb hbd1 with ⟨hU1, hCU, hCodeUnit, _, _⟩
  let U : ℝ := Ck ^ 3 * (bitLen d : ℝ) ^ 2 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
    Real.log ((n : ℝ) + 2) ^ 3
  have hLog3 : Real.log ((n : ℝ) + 2) ^ 2 ≤ Real.log ((n : ℝ) + 2) ^ 3 :=
    (le_mul_of_one_le_right (sq_nonneg _) hlog1).trans_eq (by ring)
  have hCk1 : 1 ≤ Ck := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) ⌈α⌉₊]) hca
  have hPrepU : 160000 * ((⌈α⌉₊ : ℝ) + 2) ^ 2 * (bitLen d : ℝ) ^ 2 *
      ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Real.log ((n : ℝ) + 2) ^ 2 ≤ 160000 * U := by
    have hpow : ((⌈α⌉₊ : ℝ) + 2) ^ 2 ≤ Ck ^ 3 :=
      (le_trans (pow_le_pow_left₀ (by positivity) hca 2)
        (le_mul_of_one_le_right (sq_nonneg _) hCk1)).trans_eq (by ring)
    calc 160000 * ((⌈α⌉₊ : ℝ) + 2) ^ 2 * (bitLen d : ℝ) ^ 2 *
          ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Real.log ((n : ℝ) + 2) ^ 2
        ≤ 160000 * Ck ^ 3 * (bitLen d : ℝ) ^ 2 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
            Real.log ((n : ℝ) + 2) ^ 3 := by gcongr
      _ = 160000 * U := by dsimp only [U]; ring
  have hBsgsU : 49920 * ((⌈β⌉₊ : ℝ) + 2) ^ 3 * (bitLen d : ℝ) ^ 2 * (n : ℝ) ^ β *
      Real.log ((n : ℝ) + 2) ^ 3 ≤ 49920 * U := by
    have hnb : (n : ℝ) ^ β ≤ (n : ℝ) ^ (α + δ) + (n : ℝ) ^ β := by
      linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (α + δ) by positivity]
    calc 49920 * ((⌈β⌉₊ : ℝ) + 2) ^ 3 * (bitLen d : ℝ) ^ 2 * (n : ℝ) ^ β *
          Real.log ((n : ℝ) + 2) ^ 3
        ≤ 49920 * Ck ^ 3 * (bitLen d : ℝ) ^ 2 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
            Real.log ((n : ℝ) + 2) ^ 3 := by gcongr
      _ = 49920 * U := by dsimp only [U]; ring
  have hsub : ∀ x : ℕ, (x : ℝ) ≤ 3 * (n : ℝ) ^ (2 * β) →
      ((max (bitLen x) (bitLen 1) : ℕ) : ℝ) ≤ 4 * U := fun x hx => by
    have hbx := strongDivisorPair_small_bitLen_le hn hx
    rw [show ((max (bitLen x) (bitLen 1) : ℕ) : ℝ) = max (bitLen x : ℝ) (bitLen 1 : ℝ) by
      push_cast; rfl]
    exact max_le (by
      have : 0 ≤ Real.log ((n : ℝ) + 2) := by linarith
      have : 4 * ((⌈2 * β⌉₊ : ℝ) + 2) * Real.log ((n : ℝ) + 2) ≤ 4 * Ck * Real.log ((n : ℝ) + 2) :=
        by gcongr
      linarith) (by rw [bitLen_one]; push_cast; linarith [hU1])
  have hCostR : ((gapIntIntervalProg S T).bitCostInt (d, a, b) : ℝ) ≤ (Btotal : ℝ) := by
    exact_mod_cast hProg.2
  have hbl1 : (bitLen 1 : ℝ) = 1 := by rw [bitLen_one]; norm_num
  have hcsU : (cs : ℝ) ≤ 50 * U := by linarith [hCodeS.2]
  have hctU : (ct : ℝ) ≤ 50 * U := by linarith [hCodeT.2]
  have hbsU := le_trans hCostS hPrepU; have hbtU := le_trans hCostT hPrepU
  have hbbU := le_trans hCostB hBsgsU; have haU := hsub a haR; have hbU := hsub b hbR
  push_cast at haU hbU; rw [hbl1] at haU hbU
  dsimp only [Btotal, bs, bt, bb] at hCostR; push_cast at hCostR; rw [hbl1] at hCostR
  have hUeq : 400000 * U = 400000 * Ck ^ 3 * (bitLen d : ℝ) ^ 2 *
      ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Real.log ((n : ℝ) + 2) ^ 3 := by dsimp only [U]; ring
  linarith

/-- Algebraic program factoring `intDiffSeq1 S.toList T.toList i` via mixed-radix GAP lookup
and an oracle factoring program `P`. -/
public def factorDiffProg
    (P : Computability.IntAlgProg (.prod .nat .nat) (.list .nat))
    (n : ℕ) (S T : Nat.GeneralizedAP) : Computability.IntAlgProg .nat (.list .nat) where
  expr i :=
    .letBind (.natLit 1) fun one => .letBind (.natSub i one) fun idx =>
    .letBind (.natLit S.prodSize) fun sSize => .letBind (.natMod idx sSize) fun j =>
    .letBind (.natDiv idx sSize) fun ell => .letBind (gapCodeExpr (encodeGAP S)) fun sCode =>
    .letBind (.pair sCode j) fun sjArg => .letBind (gapIndexProg.expr sjArg) fun s =>
    .letBind (gapCodeExpr (encodeGAP T)) fun tCode =>
    .letBind (.pair tCode ell) fun tellArg => .letBind (gapIndexProg.expr tellArg) fun t =>
    .letBind (.natSub s t) fun m => .letBind (.natLit n) fun nVal =>
    .letBind (.pair nVal m) fun nmArg => P.expr nmArg

private theorem fastIntOpCost_gap_exp_bound {n M j : ℕ} {α β : ℝ}
    (hn : 1 ≤ n) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hM : (M : ℝ) ≤ Real.exp ((n : ℝ) ^ α) + (n : ℝ) ^ β)
    (hj : (j : ℝ) ≤ (n : ℝ) ^ (2 * β)) :
    (fastIntOpCost (M + j + 2) (M + j + 2) : ℝ) ≤
      768 * ((⌈α⌉₊ : ℝ) + (⌈2 * β⌉₊ : ℝ) + 6) ^ 3 * (n : ℝ) ^ α *
        Real.log ((n : ℝ) + 2) ^ 3 := by
  let q : ℕ := ⌈2 * β⌉₊ + 4; let B : ℝ := (n : ℝ) ^ α + (q : ℝ) * Real.log ((n : ℝ) + 2)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hna1 := Real.one_le_rpow hn1 hα; have hlog1 := one_le_log_add_two hn
  have hB1 : 1 ≤ B := by
    dsimp only [B]; linarith [show (0 : ℝ) ≤ (q : ℝ) * Real.log ((n : ℝ) + 2) by positivity]
  have hExp : ((M + j + 2 : ℕ) : ℝ) ≤ Real.exp B := by
    have hnb := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : β ≤ 2 * β)
    have hn2b : (n : ℝ) ^ (2 * β) ≤ ((n : ℝ) + 2) ^ ⌈2 * β⌉₊ :=
      (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)).trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)).trans_eq
          (Real.rpow_natCast _ _))
    have hpow2 : (4 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
    have h1pow : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ ⌈2 * β⌉₊ := one_le_pow₀ (by linarith)
    have hpoly : (n : ℝ) ^ β + (n : ℝ) ^ (2 * β) + 2 ≤ ((n : ℝ) + 2) ^ (⌈2 * β⌉₊ + 2) := by
      calc (n : ℝ) ^ β + (n : ℝ) ^ (2 * β) + 2 ≤ 4 * ((n : ℝ) + 2) ^ ⌈2 * β⌉₊ := by linarith
        _ ≤ ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 2) ^ ⌈2 * β⌉₊ := by gcongr
        _ = ((n : ℝ) + 2) ^ (⌈2 * β⌉₊ + 2) := by rw [← pow_add, Nat.add_comm 2 _]
    have hexp1 : 1 ≤ Real.exp ((n : ℝ) ^ α) := Real.one_le_exp (by positivity)
    have hpowPos : 1 ≤ ((n : ℝ) + 2) ^ (⌈2 * β⌉₊ + 2) := one_le_pow₀ (by linarith)
    have hExpEq : Real.exp B = Real.exp ((n : ℝ) ^ α) * ((n : ℝ) + 2) ^ q := by
      dsimp only [B]
      rw [Real.exp_add, mul_comm (q : ℝ) _, Real.exp_mul, Real.exp_log (by linarith),
        Real.rpow_natCast]
    have h2sq : (2 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
    calc ((M + j + 2 : ℕ) : ℝ) = (M : ℝ) + (j : ℝ) + 2 := by push_cast; ring
      _ ≤ Real.exp ((n : ℝ) ^ α) + ((n : ℝ) + 2) ^ (⌈2 * β⌉₊ + 2) := by linarith
      _ ≤ 2 * Real.exp ((n : ℝ) ^ α) * ((n : ℝ) + 2) ^ (⌈2 * β⌉₊ + 2) := by nlinarith
      _ = Real.exp ((n : ℝ) ^ α) * ((n : ℝ) + 2) ^ (⌈2 * β⌉₊ + 2) * 2 := by ring
      _ ≤ Real.exp ((n : ℝ) ^ α) * ((n : ℝ) + 2) ^ (⌈2 * β⌉₊ + 2) * ((n : ℝ) + 2) ^ 2 := by gcongr
      _ = Real.exp B := by rw [hExpEq, show q = (⌈2 * β⌉₊ + 2) + 2 from rfl, pow_add]; ring
  have hFast := int_fastIntOpCost_le_of_le_exp (by omega : 1 ≤ M + j + 2) hB1 hExp
  let K0 : ℝ := (⌈α⌉₊ : ℝ) + (⌈2 * β⌉₊ : ℝ) + 6
  have hB' : B ≤ K0 * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) := by
    have h1 := le_mul_of_one_le_right (by positivity : 0 ≤ (n : ℝ) ^ α) hlog1
    have h2 : (q : ℝ) * Real.log ((n : ℝ) + 2) ≤ (q : ℝ) * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) :=
      by rw [mul_assoc, mul_comm ((n : ℝ) ^ α), ← mul_assoc]
         exact le_mul_of_one_le_right (by positivity) hna1
    have h1q : 1 + (q : ℝ) ≤ K0 := by
      dsimp only [q, K0]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈α⌉₊]
    have : B ≤ (1 + (q : ℝ)) * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) := by dsimp only [B]; linarith
    exact le_trans this (by gcongr)
  have hLog_ub : Real.log (B + 2) ≤ 2 * K0 * Real.log ((n : ℝ) + 2) := by
    have hlog2n : Real.log ((n : ℝ) + 2) ≤ 2 * (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (n : ℝ) + 2)]
    have hnaCeil : (n : ℝ) ^ α ≤ (n : ℝ) ^ (⌈α⌉₊ + 1) :=
      (Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith [Nat.le_ceil α])).trans_eq
        (Real.rpow_natCast _ _)
    have hnPow : (n : ℝ) ≤ (n : ℝ) ^ (⌈α⌉₊ + 1) :=
      (pow_one (n : ℝ)).symm.le.trans (pow_le_pow_right₀ hn1 (by omega))
    have h1Pow : (1 : ℝ) ≤ (n : ℝ) ^ (⌈α⌉₊ + 1) := one_le_pow₀ hn1
    have hB2_le : B + 2 ≤ (2 * (q : ℝ) + 3) * (n : ℝ) ^ (⌈α⌉₊ + 1) := by
      dsimp only [B]
      have hm1 : (q : ℝ) * Real.log ((n : ℝ) + 2) ≤ (q : ℝ) * (2 * (n : ℝ)) := by gcongr
      have hm2 : (q : ℝ) * (2 * (n : ℝ)) ≤ (q : ℝ) * (2 * (n : ℝ) ^ (⌈α⌉₊ + 1)) := by gcongr
      linarith
    have hlogB2 : Real.log (B + 2) ≤
        Real.log (2 * (q : ℝ) + 3) + Real.log ((n : ℝ) ^ (⌈α⌉₊ + 1)) := by
      rw [← Real.log_mul (by positivity)
        (by positivity)]; exact Real.log_le_log (by linarith) hB2_le
    have h0 : Real.log (2 * (q : ℝ) + 3) ≤ 2 * (q : ℝ) + 3 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (q : ℝ) + 3)]
    have hlogConst : Real.log (2 * (q : ℝ) + 3) ≤ (2 * (q : ℝ) + 3) * Real.log ((n : ℝ) + 2) :=
      le_trans h0 (le_mul_of_one_le_right (by positivity) hlog1)
    have hlogPow : Real.log ((n : ℝ) ^ (⌈α⌉₊ + 1)) ≤ ((⌈α⌉₊ : ℝ) + 1) * Real.log ((n : ℝ) + 2) := by
      rw [Real.log_pow]; push_cast
      have hln := Real.log_le_log (by positivity : 0 < (n : ℝ))
        (by linarith : (n : ℝ) ≤ (n : ℝ) + 2)
      gcongr
    have h2q : 2 * (q : ℝ) + (⌈α⌉₊ : ℝ) + 4 ≤ 2 * K0 := by dsimp only [q, K0]; push_cast; linarith
    calc Real.log (B + 2) ≤ (2 * (q : ℝ) + (⌈α⌉₊ : ℝ) + 4) * Real.log ((n : ℝ) + 2) := by linarith
      _ ≤ 2 * K0 * Real.log ((n : ℝ) + 2) := by gcongr
  have hLogSq := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hLog_ub 2
  have hBnn : 0 ≤ B := by linarith
  have hLnn : 0 ≤ Real.log (B + 2) ^ 2 := sq_nonneg _
  calc (fastIntOpCost (M + j + 2) (M + j + 2) : ℝ) ≤ 192 * B * Real.log (B + 2) ^ 2 := hFast
    _ ≤ 192 * (K0 * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2)) *
          (2 * K0 * Real.log ((n : ℝ) + 2)) ^ 2 := by gcongr
    _ = 768 * K0 ^ 3 * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) ^ 3 := by ring

private theorem factorDiff_gap_cost_bound {n M j : ℕ} {α β δ : ℝ}
    {g : Nat.GeneralizedAP} (hn : 1 ≤ n) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (hDim : (g.dim : ℝ) ≤ (n : ℝ) ^ δ) (hM : (M : ℝ) ≤ Real.exp ((n : ℝ) ^ α) + (n : ℝ) ^ β)
    (hj : (j : ℝ) ≤ (n : ℝ) ^ (2 * β)) :
    let Ck : ℝ := (⌈α⌉₊ : ℝ) + (⌈2 * β⌉₊ : ℝ) + 6
    (24 * (g.dim + 1) * fastIntOpCost (M + j + 2) (M + j + 2) : ℝ) ≤
      36864 * Ck ^ 3 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Real.log ((n : ℝ) + 2) ^ 3 := by
  intro Ck
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnd1 := Real.one_le_rpow hn1 hδ
  have hDim1 : (g.dim : ℝ) + 1 ≤ 2 * (n : ℝ) ^ δ := by linarith
  have hFst := fastIntOpCost_gap_exp_bound hn hα hβ hM hj
  have h2 : (n : ℝ) ^ δ * (n : ℝ) ^ α = (n : ℝ) ^ (α + δ) := by
    rw [mul_comm, ← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ))]
  have hNad : (n : ℝ) ^ (α + δ) ≤ (n : ℝ) ^ (α + δ) + (n : ℝ) ^ β := by
    linarith [show (0 : ℝ) ≤ (n : ℝ) ^ β by positivity]
  have hlognn : 0 ≤ Real.log ((n : ℝ) + 2) ^ 3 := by have := one_le_log_add_two hn; positivity
  have hCknn : 0 ≤ Ck ^ 3 := by dsimp only [Ck]; positivity
  calc 24 * ((g.dim : ℝ) + 1) * (fastIntOpCost (M + j + 2) (M + j + 2) : ℝ)
      ≤ 24 * (2 * (n : ℝ) ^ δ) *
          (768 * Ck ^ 3 * (n : ℝ) ^ α * Real.log ((n : ℝ) + 2) ^ 3) := by gcongr
    _ = 36864 * Ck ^ 3 * ((n : ℝ) ^ δ * (n : ℝ) ^ α) * Real.log ((n : ℝ) + 2) ^ 3 := by ring
    _ = 36864 * Ck ^ 3 * (n : ℝ) ^ (α + δ) * Real.log ((n : ℝ) + 2) ^ 3 := by rw [h2]
    _ ≤ 36864 * Ck ^ 3 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Real.log ((n : ℝ) + 2) ^ 3 := by gcongr

/-- Evaluation and bit-cost bound for `factorDiffProg` under `IsStrongDivisorPair`. -/
public theorem factorDiffProg_spec
    {n i : ℕ} {α β δ : ℝ} {S T : Nat.GeneralizedAP}
    {P : Computability.IntAlgProg (.prod .nat .nat) (.list .nat)} {CP : ℝ}
    (hn : 1 ≤ n) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (hPair : IsStrongDivisorPair n α β δ S T)
    (hi1 : 1 ≤ i) (hi2 : i ≤ S.prodSize * T.prodSize)
    (hP : ∀ s ∈ S.toFinset, ∀ t ∈ T.toFinset,
      let m : ℕ := ((s : ℤ) - (t : ℤ)).toNat
      P.evalInt (n, m) = m.primeFactorsList ∧ (P.bitCostInt (n, m) : ℝ) ≤ CP) :
    (factorDiffProg P n S T).evalInt i = (intDiffSeq1 S.toList T.toList i).primeFactorsList ∧
      ((factorDiffProg P n S T).bitCostInt i : ℝ) ≤
        80000 * ((⌈α⌉₊ : ℝ) + (⌈2 * β⌉₊ : ℝ) + 6) ^ 3 *
          ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Real.log ((n : ℝ) + 2) ^ 3 + CP := by
  have hPairCopy := isStrongDivisorPair_iff.mp hPair
  rcases hPairCopy with ⟨_, _, hDimS, hDimT, hCS, hCT, hElemS, hElemT, hProdS, hProdT, _⟩
  let K := ⌊Real.exp ((n : ℝ) ^ α)⌋₊ + ⌊(n : ℝ) ^ β⌋₊
  have hCodeS := strongDivisorPair_gapCode_cost hn hα hδ hDimS hProdS hCS
  have hCodeT := strongDivisorPair_gapCode_cost hn hα hδ hDimT hProdT hCT
  have hSpos := prodSize_pos S.components; have hTpos := prodSize_pos T.components
  let idx := i - 1; let j := idx % S.prodSize; let ell := idx / S.prodSize
  have hj : j < S.prodSize := Nat.mod_lt idx hSpos
  have hidx : idx < S.prodSize * T.prodSize := by omega
  have hell : ell < T.prodSize := by dsimp only [ell]; exact Nat.div_lt_of_lt_mul hidx
  have hjLen : j < S.toList.length := by rw [gap_toList_length]; exact hj
  have hellLen : ell < T.toList.length := by rw [gap_toList_length]; exact hell
  let s := S.toList[j]'hjLen; let t := T.toList[ell]'hellLen
  have hsMem : s ∈ S.toFinset := by
    rw [Nat.GeneralizedAP.toFinset_eq_toList_toFinset,
      List.mem_toFinset]; exact List.getElem_mem hjLen
  have htMem : t ∈ T.toFinset := by
    rw [Nat.GeneralizedAP.toFinset_eq_toList_toFinset,
      List.mem_toFinset]; exact List.getElem_mem hellLen
  have hsK : s ≤ K := le_trans (Nat.le_floor (hElemS s hsMem).2) (Nat.le_add_right _ _)
  have htK : t ≤ K := le_trans (Nat.le_floor (hElemT t htMem).2) (Nat.le_add_right _ _)
  have hM_S : ∀ p ∈ S.components, p.start ≤ K ∧ p.step ≤ K ∧ p.bound ≤ K := fun p hp =>
    hCodeS.1 (p.start, p.step, p.bound) (by rw [encodeGAP_def]; exact List.mem_map.2 ⟨p, hp, rfl⟩)
  have hM_T : ∀ p ∈ T.components, p.start ≤ K ∧ p.step ≤ K ∧ p.bound ≤ K := fun p hp =>
    hCodeT.1 (p.start, p.step, p.bound) (by rw [encodeGAP_def]; exact List.mem_map.2 ⟨p, hp, rfl⟩)
  have hGapS := gapIndexProg_evalAndCost_fast hj hM_S hsK
  have hGapT := gapIndexProg_evalAndCost_fast hell hM_T htK
  have hDiffEq : s - t = intDiffSeq1 S.toList T.toList i := by
    rw [intDiffSeq1_def, intDiffSeq_def, gap_toList_length S,
      int_getD_eq_getElem S.toList 0 hjLen, int_getD_eq_getElem T.toList 0 hellLen]
  have hts : t < s := (strongDivisorPair_intDiffSeq1_bounds hPair).1 s hsMem t htMem
  rcases hP s hsMem t htMem with ⟨hPEval, hPCost⟩
  rw [show ((s : ℤ) - (t : ℤ)).toNat = s - t by omega] at hPEval hPCost
  let bs := 24 * (S.dim + 1) * fastIntOpCost (K + j + 2) (K + j + 2)
  let bt := 24 * (T.dim + 1) * fastIntOpCost (K + ell + 2) (K + ell + 2)
  let cs := 1 + 6 * (encodeGAP S).length * bitLen K
  let ct := 1 + 6 * (encodeGAP T).length * bitLen K
  let Btotal := bitLen 1 + (max (bitLen i) (bitLen 1) + (bitLen S.prodSize +
    (fastIntOpCost idx S.prodSize + (fastIntOpCost idx S.prodSize + (cs + (1 + (bs +
      (ct + (1 + (bt + (max (bitLen s) (bitLen t) + (bitLen n +
        (1 + P.bitCostInt (n, s - t))))))))))))))
  have hProg := int_prog_of_evalAndCost (factorDiffProg P n S T) i (s - t).primeFactorsList
      Btotal (by
    change intEvalAndCost ((factorDiffProg P n S T).expr { down := i })
      ((s - t).primeFactorsList.map fun a => ({ down := a } : ValTy.Sem ℚ .nat)) Btotal
    dsimp only [factorDiffProg]
    apply intEvalAndCost_let_natLit; apply intEvalAndCost_let_natSub
    apply intEvalAndCost_let_natLit; apply intEvalAndCost_let_natMod
    apply intEvalAndCost_let_natDiv
    refine intEvalAndCost_letBind (gapCodeExpr_spec hCodeS.1) (intEvalAndCost_let_pair ?_)
    refine intEvalAndCost_letBind hGapS (intEvalAndCost_letBind (gapCodeExpr_spec hCodeT.1)
      (intEvalAndCost_let_pair (intEvalAndCost_letBind hGapT ?_)))
    apply intEvalAndCost_let_natSub; apply intEvalAndCost_let_natLit; apply intEvalAndCost_let_pair
    exact intEvalAndCost_prog P (n, s - t) (s - t).primeFactorsList (P.bitCostInt (n, s - t))
      hPEval le_rfl)
  refine ⟨by rw [hProg.1, hDiffEq], ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog1 := one_le_log_add_two hn
  let Ck : ℝ := (⌈α⌉₊ : ℝ) + (⌈2 * β⌉₊ : ℝ) + 6
  have hcb : (⌈β⌉₊ : ℝ) + 2 ≤ Ck := by
    have : (⌈β⌉₊ : ℝ) ≤ (⌈2 * β⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_mono (by linarith)
    dsimp only [Ck]; linarith [Nat.cast_nonneg (α := ℝ) ⌈α⌉₊]
  have hc2b : (⌈2 * β⌉₊ : ℝ) + 2 ≤ Ck := by
    dsimp only [Ck]; linarith [Nat.cast_nonneg (α := ℝ) ⌈α⌉₊]
  rcases sdp_U_bounds (n := n) (α := α) (β := β) (δ := δ) (Ck := Ck) (B := 1)
    hn hα hδ hc2b hcb le_rfl with ⟨hU1, hCU, hCodeUnit, hAlphaUnit, _⟩
  let U : ℝ := Ck ^ 3 * 1 ^ 2 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Real.log ((n : ℝ) + 2) ^ 3
  have hU1' : 1 ≤ U := hU1
  have hST := strongDivisorPair_prodSize_le hn hProdS hProdT
  have hiR : (i : ℝ) ≤ 3 * (n : ℝ) ^ (2 * β) := le_trans (by exact_mod_cast hi2) hST
  have hidxR : (idx : ℝ) ≤ 3 * (n : ℝ) ^ (2 * β) := le_trans (by exact_mod_cast Nat.sub_le i 1) hiR
  have hnb2b := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : β ≤ 2 * β)
  have hsSizeR : (S.prodSize : ℝ) ≤ 3 * (n : ℝ) ^ (2 * β) := by linarith
  have hjR : (j : ℝ) ≤ (n : ℝ) ^ (2 * β) :=
    le_trans (by exact_mod_cast hj.le : (j : ℝ) ≤ (S.prodSize : ℝ)) (by linarith)
  have hellR : (ell : ℝ) ≤ (n : ℝ) ^ (2 * β) :=
    le_trans (by exact_mod_cast hell.le : (ell : ℝ) ≤ (T.prodSize : ℝ)) (by linarith)
  have hMR : (K : ℝ) ≤ Real.exp ((n : ℝ) ^ α) + (n : ℝ) ^ β := by
    dsimp only [K]; push_cast
    linarith [Nat.floor_le (Real.exp_pos ((n : ℝ) ^ α)).le,
      Nat.floor_le (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ β)]
  have hBsR : (bs : ℝ) ≤ 36864 * U := by
    have h := factorDiff_gap_cost_bound hn hα hβ hδ hDimS hMR hjR
    dsimp only [bs, U]; push_cast; linarith
  have hBtR : (bt : ℝ) ≤ 36864 * U := by
    have h := factorDiff_gap_cost_bound hn hα hβ hδ hDimT hMR hellR
    dsimp only [bt, U]; push_cast; linarith
  have hSmall : ∀ x : ℕ, (x : ℝ) ≤ 3 * (n : ℝ) ^ (2 * β) →
      (bitLen x : ℝ) ≤ 4 * Ck * Real.log ((n : ℝ) + 2) := fun x hx =>
    le_trans (strongDivisorPair_small_bitLen_le hn hx)
      (by have : 0 ≤ Real.log ((n : ℝ) + 2) := by linarith
          gcongr)
  have hSmallU : ∀ x : ℕ, (x : ℝ) ≤ 3 * (n : ℝ) ^ (2 * β) → (bitLen x : ℝ) ≤ 4 * U := fun x hx => by
    have := hSmall x hx; dsimp only [U] at hCU ⊢; linarith
  have hbiU := hSmallU i hiR; have hbszU := hSmallU S.prodSize hsSizeR
  have hFstIdx : (fastIntOpCost idx S.prodSize : ℝ) ≤ 64 * U := by
    have hle : (fastIntOpCost idx S.prodSize : ℝ) ≤ (bitLen (max idx S.prodSize) : ℝ) ^ 3 := by
      exact_mod_cast int_fastIntOpCost_le_cube (le_max_left idx S.prodSize)
        (le_max_right idx S.prodSize)
    have hblMax : (bitLen (max idx S.prodSize) : ℝ) ≤ 4 * Ck * Real.log ((n : ℝ) + 2) := by
      rcases le_total idx S.prodSize with h | h
      · rw [max_eq_right h]; exact hSmall S.prodSize hsSizeR
      · rw [max_eq_left h]; exact hSmall idx hidxR
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hblMax 3
    dsimp only [U] at *; linarith
  have hblK7 : (bitLen K : ℝ) ≤ 7 * U := by
    have hblK := strongDivisorPair_bitLen_M_le (β := β) hn hα
    dsimp only [K, U] at hAlphaUnit ⊢; linarith
  have hbls : (bitLen s : ℝ) ≤ 7 * U :=
    le_trans (by exact_mod_cast (bitLen_mono hsK : bitLen s ≤ bitLen K)) hblK7
  have hblt : (bitLen t : ℝ) ≤ 7 * U :=
    le_trans (by exact_mod_cast (bitLen_mono htK : bitLen t ≤ bitLen K)) hblK7
  have hbln : (bitLen n : ℝ) ≤ 4 * U := by
    have h4n := int_bitLen_le_four_mul_log_add_two n
    have hCk1 : (1 : ℝ) ≤ Ck := by
      have : (0 : ℝ) ≤ (⌈α⌉₊ : ℝ) + (⌈2 * β⌉₊ : ℝ) := by positivity
      dsimp only [Ck]; linarith
    have h4Ck := mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ 4 * Ck)
      (by linarith : 0 ≤ Real.log ((n : ℝ) + 2))
    dsimp only [U] at hCU ⊢; linarith
  have hbl1 : (bitLen 1 : ℝ) = 1 := by rw [bitLen_one]; norm_num
  have hmaxI1 : max (bitLen i : ℝ) (bitLen 1 : ℝ) ≤ 4 * U :=
    max_le hbiU (by rw [hbl1]; linarith [hU1'])
  have hmaxST : max (bitLen s : ℝ) (bitLen t : ℝ) ≤ 7 * U := max_le hbls hblt
  have hCostR : ((factorDiffProg P n S T).bitCostInt i : ℝ) ≤ (Btotal : ℝ) := by
    exact_mod_cast hProg.2
  dsimp only [Btotal] at hCostR; push_cast at hCostR; rw [hbl1] at hmaxI1 hCostR
  have hcsU : (cs : ℝ) ≤ 50 * U := by
    have hcs := hCodeS.2; push_cast at hcs
    dsimp only [cs, K]; push_cast; dsimp only [U] at hCodeUnit ⊢; linarith
  have hctU : (ct : ℝ) ≤ 50 * U := by
    have hct := hCodeT.2; push_cast at hct
    dsimp only [ct, K]; push_cast; dsimp only [U] at hCodeUnit ⊢; linarith
  have hUeq : 80000 * U = 80000 * Ck ^ 3 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) *
      Real.log ((n : ℝ) + 2) ^ 3 := by dsimp only [U]; ring
  linarith

/-! ## Main Factoring Algorithm (`intFactorMainProg`) and Theorem 5.5 -/

/-- Main integer factoring program combining `recurSplitIntProg`, `gapIntIntervalProg`,
and `factorDiffProg` on input `(N, S.prodSize * T.prodSize)`. -/
public def intFactorMainProg
    (P : Computability.IntAlgProg (.prod .nat .nat) (.list .nat))
    (n : ℕ) (S T : Nat.GeneralizedAP) : Computability.IntAlgProg .nat (.list .nat) where
  expr N :=
    .letBind (.natLit (S.prodSize * T.prodSize)) fun r =>
    .letBind (.pair N r) fun arg =>
    (recurSplitIntProg (gapIntIntervalProg S T) (factorDiffProg P n S T)).expr arg

/-- Evaluation identity for `intFactorMainProg` via `recurSplitIntProg`. -/
public theorem intFactorMainProg_evalInt_eq
    (P : Computability.IntAlgProg (.prod .nat .nat) (.list .nat))
    (n : ℕ) (S T : Nat.GeneralizedAP) (N : ℕ) :
    (intFactorMainProg P n S T).evalInt N =
      (recurSplitIntProg (gapIntIntervalProg S T) (factorDiffProg P n S T)).evalInt
        (N, S.prodSize * T.prodSize) := by rfl

/-- Fixed-`n` correctness and bit-cost theorem for `intFactorMainProg`. -/
public theorem intFactorMainProg_spec_fixed
    {n N : ℕ} {α β δ : ℝ} {S T : Nat.GeneralizedAP}
    {P : Computability.IntAlgProg (.prod .nat .nat) (.list .nat)} {CP : ℝ} {cP : ℕ}
    (hn : 2 ≤ n) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hCP : 0 ≤ CP)
    (hPair : IsStrongDivisorPair n α β δ S T) (hSqrt : Nat.sqrt N = n)
    (hP : ∀ s ∈ S.toFinset, ∀ t ∈ T.toFinset,
      let m : ℕ := ((s : ℤ) - (t : ℤ)).toNat
      P.evalInt (n, m) = m.primeFactorsList ∧
      (P.bitCostInt (n, m) : ℝ) ≤ CP * (n : ℝ) ^ α * (Real.log ((n : ℝ) + 2)) ^ cP) :
    (intFactorMainProg P n S T).evalInt N = N.primeFactorsList ∧
      ((intFactorMainProg P n S T).bitCostInt N : ℝ) ≤
        (2 : ℝ) ^ 29 * max 1 (3200000 * ((⌈α⌉₊ : ℝ) + (⌈2 * β⌉₊ : ℝ) + 6) ^ 3 + CP) *
          ((⌈β⌉₊ : ℝ) + 2) ^ 5 * (N : ℝ) ^ (max (α + δ) β / 2) *
          (Real.log ((N : ℝ) + 2)) ^ (max 4 cP + 10) := by
  have hsq : n ^ 2 ≤ N := by rw [← hSqrt]; exact Nat.sqrt_le' N
  have hN2 : 2 ≤ N := by nlinarith
  have hn1 : 1 ≤ n := by omega
  have hN1 : 1 ≤ N := by omega
  have hn_le_N : n ≤ N := by rw [← hSqrt]; exact Nat.sqrt_le_self N
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hlogN1 := one_le_log_add_two hN1; have hlogn1 := one_le_log_add_two hn1
  have hlognN : Real.log ((n : ℝ) + 2) ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hn_le_N 2)
  have hPairCopy := isStrongDivisorPair_iff.mp hPair
  rcases hPairCopy with ⟨_, _, _, _, _, _, _, _, hProdS, hProdT, _⟩
  let r := S.prodSize * T.prodSize; let γ := max (α + δ) β
  have hγ : 0 ≤ γ := le_trans hβ (le_max_right _ _)
  let Ck : ℝ := (⌈α⌉₊ : ℝ) + (⌈2 * β⌉₊ : ℝ) + 6; let C := 3200000 * Ck ^ 3 + CP
  have hCk_nn : 0 ≤ Ck := by
    dsimp only [Ck]; linarith [Nat.cast_nonneg (α := ℝ) ⌈α⌉₊, Nat.cast_nonneg (α := ℝ) ⌈2 * β⌉₊]
  have hnaγ := Real.rpow_le_rpow_of_exponent_le hnR1
    (le_trans (by linarith : α ≤ α + δ) (le_max_left (α + δ) β))
  have hnadγ := Real.rpow_le_rpow_of_exponent_le hnR1 (le_max_left (α + δ) β)
  have hnbγ := Real.rpow_le_rpow_of_exponent_le hnR1 (le_max_right (α + δ) β)
  have hDiv : ∀ m : ℕ, 1 ≤ m → m ≤ Nat.sqrt N →
      m ∣ ∏ i ∈ Finset.Icc 1 r, intDiffSeq1 S.toList T.toList i := fun m hm1 hmn =>
    strongDivisorPair_dvd_prod_intDiffSeq1 hPair hm1 (by rwa [← hSqrt])
  have hA_mag : ∀ i ∈ Finset.Icc 1 r, 1 ≤ intDiffSeq1 S.toList T.toList i ∧
      (intDiffSeq1 S.toList T.toList i : ℝ) ≤ Real.exp ((Nat.sqrt N : ℝ) ^ γ) := fun i hi => by
    rcases (strongDivisorPair_intDiffSeq1_bounds hPair).2 i hi with ⟨h1, h2⟩
    exact ⟨h1, le_trans h2 (Real.exp_le_exp.2 (by rw [hSqrt]; exact hnaγ))⟩
  have hInt : ∀ d a b : ℕ, 2 ≤ d → d ≤ N → 1 ≤ a → a ≤ b → b ≤ r →
      (gapIntIntervalProg S T).evalInt (d, (a, b)) =
        (∏ i ∈ Finset.Icc a b, intDiffSeq1 S.toList T.toList i) % d ∧
      ((gapIntIntervalProg S T).bitCostInt (d, (a, b)) : ℝ) ≤
        C * (bitLen d : ℝ) * (Nat.sqrt N : ℝ) ^ γ * (Real.log ((N : ℝ) + 2)) ^ 4 := by
    intro d a b hd hdN ha hab hb
    rcases gapIntIntervalProg_spec hn1 (by omega : 1 ≤ d) hα hβ hδ hPair ha hab hb with ⟨he, hc⟩
    refine ⟨he, ?_⟩
    have hbdN : (bitLen d : ℝ) ≤ 4 * Real.log ((N : ℝ) + 2) :=
      le_trans (by exact_mod_cast bitLen_mono hdN) (int_bitLen_le_four_mul_log_add_two N)
    have hca0 : (0 : ℝ) ≤ (⌈α⌉₊ : ℝ) + (⌈2 * β⌉₊ : ℝ) + 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) ⌈α⌉₊, Nat.cast_nonneg (α := ℝ) ⌈2 * β⌉₊]
    have hpowK := pow_le_pow_left₀ hca0 (by dsimp only [Ck]; linarith : _ ≤ Ck) 3
    have hlog3 := pow_le_pow_left₀ (by linarith) hlognN 3
    have hbd0 : 0 ≤ (bitLen d : ℝ) := Nat.cast_nonneg _
    have hsqd : (bitLen d : ℝ) ^ 2 ≤ (bitLen d : ℝ) * (4 * Real.log ((N : ℝ) + 2)) :=
      (sq _).le.trans (mul_le_mul_of_nonneg_left hbdN hbd0)
    have hsum : (n : ℝ) ^ (α + δ) + (n : ℝ) ^ β ≤ 2 * (Nat.sqrt N : ℝ) ^ γ := by
      rw [hSqrt]; linarith
    have hnn1 : 0 ≤ (n : ℝ) ^ (α + δ) + (n : ℝ) ^ β := by positivity
    have hnn2 : 0 ≤ Real.log ((n : ℝ) + 2) ^ 3 := by positivity
    have hnn3 : 0 ≤ (bitLen d : ℝ) * (Nat.sqrt N : ℝ) ^ γ * Real.log ((N : ℝ) + 2) ^ 4 := by
      positivity
    calc ((gapIntIntervalProg S T).bitCostInt (d, a, b) : ℝ)
        ≤ 400000 * ((⌈α⌉₊ : ℝ) + (⌈2 * β⌉₊ : ℝ) + 2) ^ 3 * (bitLen d : ℝ) ^ 2 *
            ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Real.log ((n : ℝ) + 2) ^ 3 := hc
      _ ≤ 400000 * Ck ^ 3 * ((bitLen d : ℝ) * (4 * Real.log ((N : ℝ) + 2))) *
            (2 * (Nat.sqrt N : ℝ) ^ γ) * Real.log ((N : ℝ) + 2) ^ 3 := by gcongr
      _ = (3200000 * Ck ^ 3) * (bitLen d : ℝ) * (Nat.sqrt N : ℝ) ^ γ * Real.log ((N : ℝ) + 2) ^ 4 :=
          by ring
      _ ≤ C * (bitLen d : ℝ) * (Nat.sqrt N : ℝ) ^ γ * Real.log ((N : ℝ) + 2) ^ 4 := by
          dsimp only [C]; nlinarith
  have hFac : ∀ i ∈ Finset.Icc 1 r,
      (factorDiffProg P n S T).evalInt i = (intDiffSeq1 S.toList T.toList i).primeFactorsList ∧
      ((factorDiffProg P n S T).bitCostInt i : ℝ) ≤
        C * (Nat.sqrt N : ℝ) ^ γ * (Real.log ((N : ℝ) + 2)) ^ (max 4 cP) := by
    intro i hi; rcases Finset.mem_Icc.1 hi with ⟨hi1, hi2⟩
    let CP_eff := CP * (n : ℝ) ^ α * (Real.log ((n : ℝ) + 2)) ^ cP
    rcases factorDiffProg_spec hn1 hα hβ hδ hPair hi1 hi2 hP with ⟨he, hc⟩
    refine ⟨he, ?_⟩
    have hlog3 : Real.log ((n : ℝ) + 2) ^ 3 ≤ Real.log ((N : ℝ) + 2) ^ (max 4 cP) :=
      le_trans (pow_le_pow_left₀ (by linarith) hlognN 3)
        (pow_le_pow_right₀ hlogN1 (le_trans (by omega : 3 ≤ 4) (le_max_left _ _)))
    have hlogcP : Real.log ((n : ℝ) + 2) ^ cP ≤ Real.log ((N : ℝ) + 2) ^ (max 4 cP) :=
      (pow_le_pow_left₀ (by linarith) hlognN cP).trans (pow_le_pow_right₀ hlogN1 (le_max_right _ _))
    have hsum : (n : ℝ) ^ (α + δ) + (n : ℝ) ^ β ≤ 2 * (Nat.sqrt N : ℝ) ^ γ := by
      rw [hSqrt]; linarith
    have h1 : 80000 * Ck ^ 3 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Real.log ((n : ℝ) + 2) ^ 3 ≤
        160000 * Ck ^ 3 * (Nat.sqrt N : ℝ) ^ γ * Real.log ((N : ℝ) + 2) ^ (max 4 cP) := by
      have : 0 ≤ Real.log ((n : ℝ) + 2) ^ 3 := by positivity
      calc 80000 * Ck ^ 3 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Real.log ((n : ℝ) + 2) ^ 3
          ≤ 80000 * Ck ^ 3 * (2 * (Nat.sqrt N : ℝ) ^ γ) * Real.log ((N : ℝ) + 2) ^ (max 4 cP) := by
              gcongr
        _ = 160000 * Ck ^ 3 * (Nat.sqrt N : ℝ) ^ γ * Real.log ((N : ℝ) + 2) ^ (max 4 cP) := by ring
    have h2 : CP_eff ≤ CP * (Nat.sqrt N : ℝ) ^ γ * Real.log ((N : ℝ) + 2) ^ (max 4 cP) := by
      dsimp only [CP_eff]
      have hna : (n : ℝ) ^ α ≤ (Nat.sqrt N : ℝ) ^ γ := by rw [hSqrt]; exact hnaγ
      have : 0 ≤ Real.log ((n : ℝ) + 2) ^ cP := by positivity
      gcongr
    have hnn : 0 ≤ (Nat.sqrt N : ℝ) ^ γ * Real.log ((N : ℝ) + 2) ^ (max 4 cP) := by positivity
    calc ((factorDiffProg P n S T).bitCostInt i : ℝ)
        ≤ 80000 * Ck ^ 3 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * Real.log ((n : ℝ) + 2) ^ 3 +
            CP_eff := hc
      _ ≤ (160000 * Ck ^ 3 + CP) * (Nat.sqrt N : ℝ) ^ γ * Real.log ((N : ℝ) + 2) ^ (max 4 cP) :=
          by linarith
      _ ≤ C * (Nat.sqrt N : ℝ) ^ γ * Real.log ((N : ℝ) + 2) ^ (max 4 cP) := by
          dsimp only [C]; nlinarith [pow_nonneg hCk_nn 3]
  have hRec := recur_split_int_rpow (gapIntIntervalProg S T) (factorDiffProg P n S T)
    (intDiffSeq1 S.toList T.toList) hγ hN2 hDiv hA_mag hInt hFac
  let br := (recurSplitIntProg (gapIntIntervalProg S T) (factorDiffProg P n S T)).bitCostInt (N, r)
  have hProg := int_prog_of_evalAndCost (intFactorMainProg P n S T) N N.primeFactorsList
      (bitLen r + (1 + br)) (by
    change intEvalAndCost ((intFactorMainProg P n S T).expr { down := N })
      (N.primeFactorsList.map fun a => ({ down := a } : ValTy.Sem ℚ .nat)) (bitLen r + (1 + br))
    dsimp only [intFactorMainProg]
    apply intEvalAndCost_let_natLit; apply intEvalAndCost_let_pair
    exact intEvalAndCost_prog _ (N, r) N.primeFactorsList br hRec.1 le_rfl)
  refine ⟨hProg.1, ?_⟩
  have hrBound : (r : ℝ) ≤ 3 * (N : ℝ) ^ β := by
    have h1 : (r : ℝ) ≤ (n : ℝ) ^ (2 * β) := by
      dsimp only [r]; push_cast
      have hmul := mul_le_mul hProdS hProdT (Nat.cast_nonneg _) (by positivity)
      rwa [rpow_two_mul hn1 β] at hmul
    have h2 : (n : ℝ) ^ (2 * β) ≤ (N : ℝ) ^ β := by
      have hsqR : (n : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hsq
      rw [show (2 * β : ℝ) = (2 : ℕ) * β by ring, Real.rpow_mul (by positivity), Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) hsqR hβ
    linarith [show (0 : ℝ) ≤ (N : ℝ) ^ β by positivity]
  have hlogR : Real.log ((r : ℝ) + 2) ≤ ((⌈β⌉₊ : ℝ) + 2) * Real.log ((N : ℝ) + 2) := by
    have := int_log_add_two_le_ceil_mul_log hN1 (Nat.cast_nonneg r) hrBound
    push_cast at this; exact this
  have hlogR5 : Real.log ((r : ℝ) + 2) ^ 5 ≤ ((⌈β⌉₊ : ℝ) + 2) ^ 5 * Real.log ((N : ℝ) + 2) ^ 5 :=
    (pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r]))
      hlogR 5).trans_eq (by ring)
  have hbr1 : (br : ℝ) ≤ (2 : ℝ) ^ 28 * max 1 C * ((⌈β⌉₊ : ℝ) + 2) ^ 5 * (N : ℝ) ^ (γ / 2) *
      Real.log ((N : ℝ) + 2) ^ (max 4 cP + 10) := by
    have hmaxc : max 4 (max 4 cP) + 5 + 5 = max 4 cP + 10 := by omega
    have hRec2 : (br : ℝ) ≤ (2 : ℝ) ^ 28 * max 1 C * (N : ℝ) ^ (γ / 2) *
        Real.log ((r : ℝ) + 2) ^ 5 * Real.log ((N : ℝ) + 2) ^ (max 4 (max 4 cP) + 5) := by
      simpa only [max_self] using hRec.2
    have hnn1 : 0 ≤ (2 : ℝ) ^ 28 * max 1 C * (N : ℝ) ^ (γ / 2) := by positivity
    have hnn2 : 0 ≤ Real.log ((N : ℝ) + 2) ^ (max 4 (max 4 cP) + 5) := by positivity
    calc (br : ℝ) ≤ (2 : ℝ) ^ 28 * max 1 C * (N : ℝ) ^ (γ / 2) * Real.log ((r : ℝ) + 2) ^ 5 *
          Real.log ((N : ℝ) + 2) ^ (max 4 (max 4 cP) + 5) := hRec2
      _ ≤ (2 : ℝ) ^ 28 * max 1 C * (N : ℝ) ^ (γ / 2) *
          (((⌈β⌉₊ : ℝ) + 2) ^ 5 * Real.log ((N : ℝ) + 2) ^ 5) *
          Real.log ((N : ℝ) + 2) ^ (max 4 (max 4 cP) + 5) := by gcongr
      _ = (2 : ℝ) ^ 28 * max 1 C * ((⌈β⌉₊ : ℝ) + 2) ^ 5 * (N : ℝ) ^ (γ / 2) *
            Real.log ((N : ℝ) + 2) ^ (max 4 (max 4 cP) + 5 + 5) := by ring
      _ = (2 : ℝ) ^ 28 * max 1 C * ((⌈β⌉₊ : ℝ) + 2) ^ 5 * (N : ℝ) ^ (γ / 2) *
            Real.log ((N : ℝ) + 2) ^ (max 4 cP + 10) := by rw [hmaxc]
  have hHead : (bitLen r : ℝ) + 1 ≤ (2 : ℝ) ^ 28 * max 1 C * ((⌈β⌉₊ : ℝ) + 2) ^ 5 *
      (N : ℝ) ^ (γ / 2) * Real.log ((N : ℝ) + 2) ^ (max 4 cP + 10) := by
    have hcb1 : (1 : ℝ) ≤ (⌈β⌉₊ : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) ⌈β⌉₊]
    have hblR : (bitLen r : ℝ) + 1 ≤ 5 * ((⌈β⌉₊ : ℝ) + 2) * Real.log ((N : ℝ) + 2) := by
      have := int_bitLen_le_four_mul_log_add_two r
      have := one_le_mul_of_one_le_of_one_le hcb1 hlogN1; linarith
    have hcb5 : (⌈β⌉₊ : ℝ) + 2 ≤ ((⌈β⌉₊ : ℝ) + 2) ^ 5 := le_self_pow₀ (by linarith) (by omega)
    have hNpow : (1 : ℝ) ≤ (N : ℝ) ^ (γ / 2) := Real.one_le_rpow hNR1 (by positivity)
    have hLogPow : Real.log ((N : ℝ) + 2) ≤ Real.log ((N : ℝ) + 2) ^ (max 4 cP + 10) :=
      le_self_pow₀ hlogN1 (by omega)
    have hmax1 : (1 : ℝ) ≤ max 1 C := le_max_left _ _
    have h5le : (5 : ℝ) ≤ (2 : ℝ) ^ 28 := by norm_num
    calc (bitLen r : ℝ) + 1 ≤ 5 * ((⌈β⌉₊ : ℝ) + 2) * Real.log ((N : ℝ) + 2) := hblR
      _ = 5 * 1 * ((⌈β⌉₊ : ℝ) + 2) * 1 * Real.log ((N : ℝ) + 2) := by ring
      _ ≤ (2 : ℝ) ^ 28 * max 1 C * ((⌈β⌉₊ : ℝ) + 2) ^ 5 * (N : ℝ) ^ (γ / 2) *
            Real.log ((N : ℝ) + 2) ^ (max 4 cP + 10) := by gcongr
  have hP2 := hProg.2
  have hCostN : (intFactorMainProg P n S T).bitCostInt N ≤ bitLen r + 1 + br := by omega
  have hCostR : ((intFactorMainProg P n S T).bitCostInt N : ℝ) ≤ (bitLen r : ℝ) + 1 + br := by
    exact_mod_cast hCostN
  linarith

/-- Theorem 5.5: deterministic integer factoring in time
`O(N^(max(α, β)/2 + ε))` from the Strong Prefactored `(α, β)`-Divisor Conjecture. -/
public theorem integer_factoring_of_strongPrefactoredDivisorConjecture_rpow
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hConj : StrongPrefactoredDivisorConjecture α β) :
    ∀ ε > 0, ∃ C : ℝ, ∀ N₀ : ℕ, ∃ n ≥ N₀,
      ∃ Alg : Computability.IntAlgProg .nat (.list .nat), ∀ N : ℕ, Nat.sqrt N = n →
        Alg.evalInt N = N.primeFactorsList ∧
        (Alg.bitCostInt N : ℝ) ≤ C * (N : ℝ) ^ (max α β / 2 + ε) := by
  rcases (strongPrefactoredDivisorConjecture_iff.1 hConj) with
    ⟨o, ho0, hoLim, P, CP, cP, hSpec⟩
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hoLim ε hε
  obtain ⟨Clog, _, hLogBd⟩ :=
    int_log_add_two_pow_le_rpow (max 4 cP + 10) (by positivity : 0 < ε / 2)
  let Kbase : ℝ := (2 : ℝ) ^ 29 *
    max 1 (3200000 * ((⌈α⌉₊ : ℝ) + (⌈2 * β⌉₊ : ℝ) + 6) ^ 3 + (CP : ℝ)) * ((⌈β⌉₊ : ℝ) + 2) ^ 5
  refine ⟨Kbase * Clog, fun N₀ => ?_⟩
  rcases hSpec (max N₀ (max N₁ 2)) with ⟨n, hn, S, T, hPair, hP⟩
  refine ⟨n, le_trans (le_max_left _ _) hn, intFactorMainProg P n S T, fun N hSqrt => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hFix := intFactorMainProg_spec_fixed hn2 hα hβ (ho0 n) (Nat.cast_nonneg CP) hPair hSqrt hP
  refine ⟨hFix.1, ?_⟩
  have hN1 : 1 ≤ N := le_trans (by rw [hSqrt]; omega : 1 ≤ Nat.sqrt N) (Nat.sqrt_le_self N)
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hon : o n ≤ ε := by
    have hlt := hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ho0 n)] at hlt; exact hlt.le
  have hExpLe : max (α + o n) β / 2 ≤ max α β / 2 + ε / 2 := by
    have : max (α + o n) β ≤ max α β + ε :=
      max_le (by linarith [le_max_left α β]) (by linarith [le_max_right α β])
    linarith
  have hPow1 := Real.rpow_le_rpow_of_exponent_le hNR1 hExpLe
  have hPow2 := hLogBd N hN1
  have hPow3 : (N : ℝ) ^ (max α β / 2 + ε / 2) * (N : ℝ) ^ (ε / 2) =
      (N : ℝ) ^ (max α β / 2 + ε) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < (N : ℝ))]; ring_nf
  have hKnn : 0 ≤ Kbase := by dsimp only [Kbase]; positivity
  have h1nn : 0 ≤ (N : ℝ) ^ (max (α + o n) β / 2) := Real.rpow_nonneg (by positivity) _
  have h2nn : 0 ≤ (Real.log ((N : ℝ) + 2)) ^ (max 4 cP + 10) :=
    pow_nonneg (by linarith [one_le_log_add_two hN1]) _
  calc ((intFactorMainProg P n S T).bitCostInt N : ℝ)
      ≤ Kbase * (N : ℝ) ^ (max (α + o n) β / 2) *
          (Real.log ((N : ℝ) + 2)) ^ (max 4 cP + 10) := hFix.2
    _ ≤ Kbase * (N : ℝ) ^ (max α β / 2 + ε / 2) * (Clog * (N : ℝ) ^ (ε / 2)) := by gcongr
    _ = Kbase * Clog * ((N : ℝ) ^ (max α β / 2 + ε / 2) * (N : ℝ) ^ (ε / 2)) := by ring
    _ = Kbase * Clog * (N : ℝ) ^ (max α β / 2 + ε) := by rw [hPow3]

/-- Theorem 5.5 (polynomial/logarithmic form): deterministic integer factoring from the
Strong Prefactored `(α, β)`-Divisor Conjecture. -/
public theorem integer_factoring_of_strongPrefactoredDivisorConjecture
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hConj : StrongPrefactoredDivisorConjecture α β) :
    ∀ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ N₀ : ℕ, ∃ n ≥ N₀,
      ∃ Alg : Computability.IntAlgProg .nat (.list .nat), ∀ N : ℕ, Nat.sqrt N = n →
        Alg.evalInt N = N.primeFactorsList ∧
        (Alg.bitCostInt N : ℝ) ≤ C * (bitLen N : ℝ) ^ 5 * ((n : ℝ) ^ (max α β + δ)) := by
  intro δ hδ
  obtain ⟨C', hC'⟩ := integer_factoring_of_strongPrefactoredDivisorConjecture_rpow hα hβ hConj
    (δ / 2) (by positivity)
  let e : ℝ := max α β / 2 + δ / 2
  have he : 0 ≤ e := by have := le_trans hα (le_max_left α β); dsimp only [e]; linarith
  let C : ℝ := max 0 C' * (4 : ℝ) ^ e
  refine ⟨C, mul_nonneg (le_max_left 0 C') (by positivity), fun N₀ => ?_⟩
  rcases hC' (max N₀ 1) with ⟨n, hn, Alg, hAlg⟩
  refine ⟨n, le_trans (le_max_left _ _) hn, Alg, fun N hSqrt => ?_⟩
  rcases hAlg N hSqrt with ⟨hEval, hCost⟩
  refine ⟨hEval, ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hN_lt : N < (n + 1) ^ 2 := by have := Nat.lt_succ_sqrt' N; rwa [hSqrt] at this
  have hN_le : (N : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : N ≤ 4 * n ^ 2)
  have hN_pow : (N : ℝ) ^ e ≤ (4 : ℝ) ^ e * (n : ℝ) ^ (max α β + δ) := by
    calc (N : ℝ) ^ e ≤ (4 * (n : ℝ) ^ 2) ^ e := Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le he
      _ = (4 : ℝ) ^ e * ((n : ℝ) ^ (2 : ℕ)) ^ e := Real.mul_rpow (by norm_num) (by positivity)
      _ = (4 : ℝ) ^ e * (n : ℝ) ^ ((2 : ℝ) * e) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ = (4 : ℝ) ^ e * (n : ℝ) ^ (max α β + δ) := by
          rw [show (2 : ℝ) * e = max α β + δ by dsimp only [e]; ring]
  have hblN : (1 : ℝ) ≤ (bitLen N : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast bitLen_pos N)
  have hNnn : (0 : ℝ) ≤ (N : ℝ) ^ e := by positivity
  have hCnn : 0 ≤ C := mul_nonneg (le_max_left 0 C') (by positivity)
  have hnpnn : 0 ≤ (n : ℝ) ^ (max α β + δ) := by positivity
  calc (Alg.bitCostInt N : ℝ) ≤ C' * (N : ℝ) ^ e := hCost
    _ ≤ max 0 C' * (N : ℝ) ^ e := by gcongr; exact le_max_right _ _
    _ ≤ max 0 C' * ((4 : ℝ) ^ e * (n : ℝ) ^ (max α β + δ)) := by gcongr
    _ = C * 1 * (n : ℝ) ^ (max α β + δ) := by dsimp only [C]; ring
    _ ≤ C * (bitLen N : ℝ) ^ 5 * (n : ℝ) ^ (max α β + δ) := by gcongr


end Papers.arxiv_2511_10851

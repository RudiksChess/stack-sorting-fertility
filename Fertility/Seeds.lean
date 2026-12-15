import Fertility

/-!
# Semillas de Defant y Kravitz
Se construyen desde el centro. Un máximo que aparece una sola vez da un
corte binario para los dos algoritmos. Esta hipótesis se separa de Rules.
-/
namespace Fertility
open List

def Binary (F : Score) := ∀ w m, Below w m → F (w ++ [m]) = cuts F F [] w
def Dead (F : Score) (x : Nat) (w : Word) :=
  ∀ u v : Word, w = u ++ v → u ≠ [] → F (x :: u) = 0

/-- Se almacenan las hipótesis para x, luego x+1 antepuesto a x::w, etc. -/
def Tower (F : Score) (x : Nat) (w : Word) : Nat → Prop
  | 0 => True
  | n+1 => Dead F x w ∧ Tower F (x+1) (x::w) n

variable {F : Score} {k d x y n : Nat} {w : Word}

theorem empty_score (R : Rules F k d) : F [] = 1 := R.pure 0 0
theorem one_score (R : Rules F k d) (a : Nat) : F [a] = 1 := R.pure a 1

theorem cuts_skip (L t : Word) (h : ∀ u v : Word, w = u ++ v → F (L ++ u) = 0) :
    cuts F F L (w ++ t) = cuts F F (L ++ w) t := by
  induction w generalizing L with
  | nil => simp
  | cons a s ih =>
    have hz := h [] (a::s) rfl
    rw [append_nil] at hz
    rw [cons_append, cuts, hz, Nat.zero_mul, Nat.zero_add, ih]
    · simp
    · intro u v he
      simpa using h (a :: u) v (by simp [he])

theorem middle (R : Rules F k d) (hw : w ≠ []) (hd : Dead F x w) (t : Word) :
    cuts F F [] (x :: (w ++ t)) =
    F (x :: (w ++ t)) + (F (w ++ t) + cuts F F (x::w) t) := by
  cases w with
  | nil => contradiction
  | cons a s =>
    rw [cuts, empty_score R, Nat.one_mul, nil_append, cons_append, cuts,
      one_score R, Nat.one_mul, cuts_skip]
    · simp
    · intro u v he
      exact hd (a::u) v (by simp [he]) (by simp)

theorem two_terms (R : Rules F k d) (hw : w ≠ []) (hd : Dead F x w) :
    cuts F F [] (x::w) = F w := by
  have e := middle R hw hd []
  have hz := hd w [] (append_nil _).symm hw
  simpa [cuts, hz] using e

theorem start_tower (R : Rules F k d) (hb : Below w x) (n : Nat) : Tower F x w n := by
  induction n generalizing w x with
  | zero => trivial
  | succ n ih =>
    constructor
    · intro u v he hu
      exact R.bad [] x u hu (below_append.mp (he ▸ hb : Below (u ++ v) x)).1
    · apply ih
      intro z hz
      rcases mem_cons.mp hz with rfl | hz
      · omega
      · have := hb z hz
        omega

theorem tower_extend (R : Rules F k d) (B : Binary F)
    (hw : w ≠ []) (hb : Below w y) (hy : x+n ≤ y)
    (hz : F w = 0) (ht : Tower F x w n) : Tower F x (w ++ [y]) n := by
  induction n generalizing w x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨hd, ht'⟩ := ht
    have hxy : Below (x::w) y := by
      intro z hh
      rcases mem_cons.mp hh with rfl | hh
      · omega
      · exact hb z hh
    constructor
    · intro u v he hu
      rcases append_eq_append_iff.mp he with ⟨s, rfl, hs⟩ | ⟨s, hs, _⟩
      · rcases append_eq_singleton_iff.mp hs.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · simpa using hd w [] (append_nil _).symm hw
        · rw [← cons_append, B _ y hxy, two_terms R hw hd, hz]
      · exact hd u s hs hu
    · rw [← cons_append]
      exact ih (by simp) hxy (by omega) (hd w [] (append_nil _).symm hw) ht'

/-- Al envolver w por x e y, su valor binario aumenta en dos. -/
theorem plus_two (R : Rules F k d) (B : Binary F) (hw : w ≠ [])
    (hd : Dead F x w) (hb : Below (x::w) y) (h1 : F w = 1) :
    F ((x::w) ++ [y]) = 1 ∧
    cuts F F [] ((x::w) ++ [y]) = cuts F F [] w + 2 := by
  have hv : F ((x::w) ++ [y]) = 1 := by rw [B _ y hb, two_terms R hw hd, h1]
  refine ⟨hv, ?_⟩
  have hy : Below w y := fun z h => hb z (mem_cons_of_mem _ h)
  have hz := hd w [] (append_nil _).symm hw
  rw [cons_append] at hv ⊢
  rw [middle R hw hd, hv, B _ y hy, cuts, hz, cuts, cons_append, empty_score R, hv]
  omega

def Bounded (k : Nat) (w : Word) := ∀ z, count z w ≤ k

theorem add_fresh (hw : Bounded k w) (hk : 0 < k) (h : x ∉ w) :
    Bounded k (x::w) ∧ Bounded k (w ++ [x]) := by
  have h1 : Bounded k (x::w) := by
    intro z
    by_cases e : x = z
    · subst z
      simp [count_eq_zero_of_not_mem h]
      exact hk
    · simpa [count_cons, e] using hw z
  refine ⟨h1, fun z => ?_⟩
  simpa [count_append, count_cons] using h1 z

/-- m fija la separación entre las letras de la izquierda y las de la derecha. -/
theorem build_seed (R : Rules F k d) (B : Binary F) {r m : Nat}
    (hr : r = 1 ∨ r = 2) (hk : 2 ≤ k) (i : Nat) (hi : i ≤ m) :
    ∃ w : Word, w ≠ [] ∧ Below w (m+2+i) ∧ Bounded k w ∧
    (∀ z ∈ w, z ≤ i+1 ∨ m+2 ≤ z) ∧ Tower F (i+2) w (m-i) ∧
    F w = 1 ∧ cuts F F [] w = r+1+2*i := by
  induction i with
  | zero =>
    refine ⟨replicate r 1, nonempty_run (by omega), below_run (by omega), ?_, ?_,
      start_tower R (below_run (by omega)) _, R.pure _ _, ?_⟩
    · intro z
      rw [count_replicate]
      split <;> omega
    · intro z h
      have := (mem_replicate.mp h).2
      omega
    · have h2 : F [1,1] = 1 := R.pure 1 2
      rcases hr with rfl | rfl <;>
        simp [replicate_succ, cuts, empty_score R, one_score R, h2]
  | succ i ih =>
    obtain ⟨w, hw, hb, hk', hgap, ht, h1, hval⟩ := ih (by omega)
    let x := i+2
    let y := m+2+i
    have hlow : Below (x::w) y := by
      intro z hz
      rcases mem_cons.mp hz with rfl | hz
      · unfold x y; omega
      · exact hb z hz
    have hx : x ∉ w := by
      intro h
      have := hgap x h
      unfold x at *
      omega
    have hy : y ∉ x::w := fun h => Nat.lt_irrefl _ (hlow y h)
    have hnew := (add_fresh (add_fresh hk' R.positive hx).1 R.positive hy).2
    rw [show m-i = (m-(i+1))+1 by omega] at ht
    obtain ⟨hd, ht'⟩ := ht
    obtain ⟨hu, he⟩ := plus_two R B hw hd hlow h1
    refine ⟨(x::w) ++ [y], by simp, below_append.mpr
      ⟨below_mono hlow (by unfold y; omega), ?_⟩, hnew, ?_, ?_, hu, ?_⟩
    · intro z hz
      simp at hz
      unfold y at hz
      omega
    · intro z hz
      simp only [mem_append, mem_cons, not_mem_nil, or_false] at hz
      rcases hz with (rfl | hz) | rfl
      · left; unfold x; omega
      · have := hgap z hz
        omega
      · right; unfold y; omega
    · exact tower_extend R B (by simp) hlow (by unfold y; omega)
        (hd w [] (append_nil _).symm hw) ht'
    · rw [he, hval]; omega

theorem seeds (R : Rules F k d) (B : Binary F) (hk : 2 ≤ k) (f : Nat) :
    ∃ w : Word, w ≠ [] ∧ Bounded k w ∧ F w = f := by
  match f with
  | 0 =>
    refine ⟨[2,1], by simp, fun x => Nat.le_trans count_le_length hk,
      R.bad [] 2 [1] (by simp) (by simp [Below])⟩
  | 1 =>
    exact ⟨[1], by simp, fun x => Nat.le_trans count_le_length R.positive, one_score R _⟩
  | t+2 =>
    let m := t/2
    let r := t%2+1
    obtain ⟨w, _, hb, hc, _, _, _, he⟩ := build_seed R B
      (r:=r) (m:=m) (by unfold r; omega) hk m (Nat.le_refl _)
    let y := m+2+m
    have hy : y ∉ w := fun h => Nat.lt_irrefl _ (hb y h)
    refine ⟨w ++ [y], by simp, (add_fresh hc R.positive hy).2, ?_⟩
    rw [B w y hb, he]
    unfold r m
    omega

/-- Teorema de transferencia con construcción de las semillas. -/
theorem spectrum (R : Rules F k d) (B : Binary F) (hk : 2 ≤ k) (f : Nat) :
    ∃ v : Word, Uniform k v ∧ F v = f := by
  obtain ⟨w, hw, hc, he⟩ := seeds R B hk f
  obtain ⟨v, hv, he'⟩ := uniformize R hw hc
  exact ⟨v, hv, he'.trans he⟩

end Fertility

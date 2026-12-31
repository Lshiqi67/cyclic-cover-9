import Ring
namespace Nine

/- MSB first, including the leading zero. See arXiv:2505.23881, Fig. 5. -/
def rosin (i : Nat) : Bool :=
  decide ((0b01011101010011100001000000110110011001101101000101011000111101111110010 / 2^(70-i)) % 2 = 1)

/- Seven bits per target, least significant block first. Data is untrusted. -/
def position (t : Nat) : Nat :=
  (0x70edebc7af9ebd6ef808334f9ebe70e1c3f7008226706dfbf62305bf72e5c834290caf720c1830a31383661d01c80320406431483183200c74e9d25340020934892a53468d25671422e08a02040ca210d34a022842d0e883a84e9d89055833504ec166cd98d42a820e663468d263090d76ec0bb6cede89026c0810af808a701d1986299326366c09b626d8a6721e32f0abd7af0ab40830a142af0e1d487861e00e521d4a90a314917489a893c244893c5c0a23478f098b161455914209846e14226a211068d15b42cd0e8956895ab0b0558f661ca8e263870e265148d264c98e6ef1e3c6c00cbc6eddbbc6ef858a700901804085820c7c5bf160858b7290c883290c9964b53834e90ca74070e1c8608c9c64c901c64305917401a8800018000c5d82534018300cb972e580022e0c1832e0ca059088204082c00c888912208890490f66a8a8854a892a0c5090d24a89126ced1986cd9b0a6e5c08a6c2850a4660c1858091983e6d198627c58a8cb63462c90caf5ab632d0ab538a861ca98870e191645149186448916a5dab52c01a892e5da973c5d80a5914a9858b16100c5211058408102cd0a882c58b0f885158f2c3c78f2a50a952ca8a8e2850a94265090f / 2^(7*t)) % 128

def goodAt (t : Nat) : Bool :=
  decide (position t < 71 ∧ ham 9 t (word 71 rosin (position t)) ≤ 1)

def checkedBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => f k && checkedBelow f k

theorem checkedBelow_sound (f : Nat → Bool) (n : Nat) (h : checkedBelow f n = true) :
    ∀ x, x < n → f x = true := by
  induction n with
  | zero => intro; omega
  | succ n ih =>
    simp only [checkedBelow, Bool.and_eq_true] at h
    intro x hx
    by_cases e : x = n
    · exact e.symm ▸ h.1
    · exact ih h.2 x (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem allTargets : checkedBelow goodAt 512 = true := by decide +kernel

theorem upper : Covers 71 rosin := by
  refine ⟨by decide, ?_⟩
  intro t ht
  exact ⟨position t, of_decide_eq_true (checkedBelow_sound goodAt 512 allTargets t ht)⟩

#print axioms upper
end Nine

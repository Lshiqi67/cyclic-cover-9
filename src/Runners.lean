import Masks
import Perms
import Sprint

namespace Speed

def end7 (last : A → Bool) (c : A) : Bool :=
  !support7 c || last c

def sixToSeven (last : A → Bool) (c : A) : Bool :=
  !support6 c || run 5 c (end7 last)

def fiveToSix (last : A → Bool) (c : A) : Bool :=
  !canonical c || run 4 c (sixToSeven last)

def fourToFive (last : A → Bool) (c : A) : Bool :=
  run 3 c (fiveToSix last)

/-- The slices only split the work. No sample is skipped. -/
def parallelAll (p : A → Bool) (xs : Array A) : Bool :=
  let jobs := (List.range (xs.size / 32 + 1)).map
    fun j => Task.spawn (fun _ => (xs.extract (j*32) (j*32+32)).all p)
  jobs.all (fun job => job.get)

def middle (last : A → Bool) (xs : Array A) : Bool :=
  parallelAll (fourToFive last) xs

end Speed

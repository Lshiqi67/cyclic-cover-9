import Fourth
import Runners

namespace Speed

def unpack4 (z : Fourth.Seed) : A :=
  tab 16 (fun i => Fourth.start4 z (Nine.bitlist 4 i))

def inputs4 : Array A := (Fourth.seeds.map unpack4).toArray

end Speed

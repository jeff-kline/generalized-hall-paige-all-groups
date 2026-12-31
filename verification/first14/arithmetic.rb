# Independent integer checks. No product or group-structure assertions here.
def adm(n,v,t)
 (n*t%2==0 || v.odd?) && (n*t%3==0 || v%3!=2) &&
  (n%4!=2 || t.even? || v%4<2)
end
def require_true(x,s)
 raise s unless x
end
# Layer records are [number of objects, colors, cells per ordered object pair, cell size].
cases={
 "J1"=>[175560,114,[[1,6,486,19**2]]],
 "M11"=>[7920,144,[[1,6,96,9**2]]],
 "M12"=>[95040,192,[[1,6,1482,8**2]]],
 "M22"=>[443520,5760,[[1,6,1710,16**2]]],
 "J2"=>[604800,300,[[1,6,960,25**2],[3,2,4,125]]],
 "M23"=>[10200960,40320,[[1,3,39690,16**2]]],
 "M24"=>[244823040,322560,[[1,3,955080,16**2]]],
 "HS"=>[44352000,10752,[[1,3,10752,64**2],[7,6,6,1024]]],
 "J3"=>[50232960,1944,[[1,2,848,243**2],[1,2,8,81*243]]],
 "McL"=>[898128000,58320,[[1,2,15120,243**2],[10,2,8,27*243]]],
 "He"=>[4030387200,6174,[[1,6,34236,343**2],[3,6,6,7*343],[3,2,12,49*343],[2,3,9,49*343]]],
 "Ru"=>[145926144000,344064,[[1,3,33222,2048**2],[7,6,6,16*2048],[7,3,9,256*2048],[8,3,21,512*2048],[7,3,6,512*2048],[21,1,5,1024*2048]]],
 "Co3"=>[495766656000,3849120,[[1,12,69120,2673**2],[55,2,32,243*81]]],
 "Suz"=>[448345497600,1105920,[[1,3,40500,3072**2],[1,3,19620,3072*1024],[15,2,18,16*1024],[15,1,18,128*1024],[6,1,405,256*1024]]]
}
separate={
 "J1"=>[60,7020,5],"M12"=>[108,10548,3],"M22"=>[20,17740,5],"J2"=>[600,24168,5]
}
counts=Hash.new(0)
cases.each{|s,(n,h,layer)|
 require_true(n==h+layer.sum{|m,c,b,t|m*m*b*t},s+" mass")
 require_true(layer.all?{|m,c,b,t|b%c==0},s+" colors")
 require_true(h%6==0,s+" H")
 if separate.key?(s)
  u,count,p=separate.fetch(s)
  require_true(n==u+count*p*p && u%4==0 && count.even?,s+" alternate")
 elsif s=="He"
  require_true(adm(h,4,1)&&!adm(h,6,1)&&h+54*2401==9*308*49,s+" patch")
 else
  require_true(h%4==0,s+" simple")
 end
 # The template order test depends on K modulo 12 only.
 [1,2,4,5].each{|d|
  ks=[2,4,8,10]
  ks<<1 if d==1
  (0..layer.size).to_a.repeated_combination(d){|mask|
   ks.each{|k|
    o=k*mask.map{|i|i==0 ? h : layer[i-1][0]*layer[i-1][1]}.inject(:*)
    [5,8].each{|v|
     if adm(o,v,1)
      counts[:direct]+=1
     elsif o%3!=0
      require_true(%w[J3 McL Co3].include?(s)&&!mask.include?(0)&&adm(o,v,3),s+" ternary")
      require_true(mask.all?{|i|layer[i-1][1]==2},s+" ternary color")
      counts[:ternary]+=1
     else
      require_true(d==1 && k==1 && v==8 && o.odd? && o%3==0 && %w[M23 M24 HS Ru Suz].include?(s),s+" mixed four-sets")
      counts[:eight]+=1
     end
    }
   }
  }
 }
 puts "#{s} mass and template arithmetic OK"
}
[30,42].each{|n|[4,6].each{|v|require_true(adm(n,v,2),"binary layer")}}
# Two-pentagon supports, independent of the quotient list.
f=(0...5).flat_map{|i|[5,(i+3)%5].map{|j|[i,(i+1)%5,j].sort}}
pairs=f.flat_map{|t|t.combination(2).to_a}
require_true(pairs.uniq.size==15&&pairs.all?{|p|pairs.count(p)==2},"pentagons")
puts "Unordered patterns and K residues, tested separately at 5 and 8"
p counts
